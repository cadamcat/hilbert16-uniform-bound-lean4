import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Flag atlases and flag dispersals

A primitive jet on an admitted flag substitution becomes a packet in two
steps. The model supplies its raw atlas on the chart, whose coefficient tree
is a prescribed terminal array, together with the finite request plans, the
coherence of its local determinations, safe-column responses on every
controlled family and uniform label growth. The controlled independent tests
through every saturated anchor sequence and the request histories on them are
then constructed independently of the model.

Source: `03-separation.tex:62–112,149–205`; `04-calculus.tex:34–158,704–794`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- The raw coefficient tree of a paired array: the children after a prefix
are the next coordinates of the nonzero exponents with that prefix. -/
def pairedPacketTree {m n : ℕ} {b : Space n} (A : PairedArray m n b) : PacketTree m n b where
  children := fun sign j α => PacketDesign.supportNext (Function.support (A sign).coeff) j α
  children_left_finite := fun sign j α M =>
    PacketDesign.supportNext_finite (Function.support (A sign).coeff)
      (A sign).prefixLeftFinite j α M
  array := A
  absent_leaf := by
    intro sign ν j hmiss
    by_contra hne
    exact hmiss ⟨ν, hne, rfl, rfl⟩

theorem pairedPacketTree_array {m n : ℕ} {b : Space n} (A : PairedArray m n b) :
    (pairedPacketTree A).array = A := rfl

/-- The raw coefficient tree of a paired array whose children are taken from
the support of the array together with a prefix-left-finite set of exponents:
the complete raw tree may retain children whose terminal subtree vanishes.
Source: `03-separation.tex:62–76`. -/
def supportPacketTree {m n : ℕ} {b : Space n} (A : PairedArray m n b) (S : Set (Retest.FlagExponent m))
    (hS : Retest.PrefixLeftFinite S) : PacketTree m n b where
  children := fun sign j α => PacketDesign.supportNext (Function.support (A sign).coeff ∪ S) j α
  children_left_finite := fun sign j α M =>
    PacketDesign.supportNext_finite _ ((A sign).prefixLeftFinite.union hS) j α M
  array := A
  absent_leaf := by
    intro sign ν j hmiss
    by_contra hne
    exact hmiss ⟨ν, Or.inl hne, rfl, rfl⟩

theorem supportPacketTree_array {m n : ℕ} {b : Space n} (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S) :
    (supportPacketTree A S hS).array = A := rfl

/-- Every controlled family of every planned finite request, with an evaluation covering its
demands on the working windows of a threshold made of the family's comparisons, has a response
whose admissible columns are all safe, including the entering-collar windows.
Source: `03-separation.tex:91–112,149–172`. -/
def SafeResponses {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (core : PacketCore Tag F n b) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) :
    Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons →
    ∀ E : ∀ i, PacketEvaluation core (T.test i),
    (∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (T.test i).InWindow H z.re →
        (T.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) →
    ∃ response : PacketResponse T E, ∀ i u,
      (response.family.test i).path.start < u →
      response.bounds.threshold.Ready (response.family.test i).path u →
      SafeColumn (response.evaluation i) response.bounds.threshold response.bounds.constant u

/-- Every admissible column of every controlled response of one packet is safe,
including the entering-collar windows. Source: `07-regular.tex:528–566`. -/
def EveryColumnSafe {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)}
    (P : PrimitivePacketConstruction A word) : Prop :=
  SafeResponses P.core P.data.plan

/-- The raw atlas of a primitive jet on an admitted flag substitution, with a
prescribed terminal array: actual scales, backgrounds and anchors of the chart,
and the actual jet as central value. Source: `04-calculus.tex:90–158`. -/
structure FlagAtlas {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) (array : PairedArray m n b) where
  Tag : Type
  core : PacketCore Tag F n b
  tree_array : core.tree.array = array
  chart_domain : core.realDomain ⊆ C.domain
  scale_identity : ∀ x hx i,
    Real.exp (core.realLogarithm x hx i).value.re = C.scale x i
  background_identity : ∀ x hx i,
    (core.realBackground x hx i).value = (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  reference_covered : ∀ᶠ q in atTop, C.reference q ∈ core.realDomain
  actual_jet : ∀ x hx, (core.realCentral x hx).value =
    (independentJet word K.transfer (A.arguments x) : ℂ)

/-- A flag dispersal: a raw atlas with its finite request plans, the coherence
of its fixed local determinations, safe-column responses on every controlled
family, and label growth at constants depending on the smaller request only.
Source: `03-separation.tex:62–205`; `04-calculus.tex:34–158,223–241,288–304`. -/
structure FlagDispersal {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) (array : PairedArray m n b)
    extends FlagAtlas A word array where
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R
  ordinary_room : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger →
    t ∈ core.ordinaryDomain
  coherenceOrder : ℕ
  coherence : PacketCoherence core coherenceOrder plan
  responses : SafeResponses core plan
  growthBound : PacketRequest m n k b → ℝ
  growth : UniformAnchorLabelGrowth core plan growthBound

end Hilbert16.OneRateLayers
