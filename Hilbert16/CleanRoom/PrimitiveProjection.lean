import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PrimitiveRealization
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The passive insertion diagram at one primitive occurrence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination

variable {a m n k M N r : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {F' : FlagSignature M r} {b' : Space N} {D : RealFlagCoordinates F' N b'}
  {Tag T : Type} {Z : PacketCore T F' N b'}

/-- The new bounded coordinates have not yet been consumed.
The old ordinary increment is the zero expression calculated
on the new chart. Source: `04-calculus.tex:1107–1137`. -/
def passiveZero (D : RealFlagCoordinates F' N b') (law : UniformDatumLaw Z) :=
  Calculation.run (fun _ : Fin 1 => Z) law.choose.regime (fun _ => 0) fun Y =>
    Y.tree.array.IsZero ∧ (∀ᶠ q in atTop, D.reference q ∈ Y.realDomain) ∧
    RootExpression.joint (.constant 0) (Fin.elim0 : Fin 0 → PacketCore T F' N b') Y

namespace PrimitiveProjection

variable (A : PrimitiveFlagMap model C) (A' : PrimitiveFlagMap model D)
  (node : Fin m ↪o Fin M) (free : Fin k ↪o Fin r) (ord : Fin n ↪ Fin N)
  (π : Space (N+r) → Space (n+k)) (law : UniformDatumLaw Z)
  (ok : (passiveZero D law).isSome)

def zero := ((passiveZero D law).get ok).core

theorem zero_law : ComplexDatumLaw (zero (D := D) law ok) := by
  have h := (Option.some_get ok).symm
  unfold passiveZero at h
  exact (Calculation.run_spec _ _ _ _ h).1.complex

theorem zero_series : (zero (D := D) law ok).tree.array.IsZero := by
  have h := (Option.some_get ok).symm
  unfold passiveZero at h
  exact (Calculation.run_spec _ _ _ _ h).1.2.2.2.2.1

theorem zero_covered :
    ∀ᶠ q in atTop, D.reference q ∈ (zero (D := D) law ok).realDomain := by
  have h := (Option.some_get ok).symm
  unfold passiveZero at h
  exact (Calculation.run_spec _ _ _ _ h).1.2.2.2.2.2.1

theorem zero_value (x) (hx : x ∈ (zero (D := D) law ok).realDomain) :
    ((zero (D := D) law ok).realCentral x hx).value = 0 := by
  have h := (Option.some_get ok).symm
  unfold passiveZero at h
  rw [(zero (D := D) law ok).realFunction_identity x hx]
  exact ((Calculation.run_spec _ _ _ _ h).1.2.2.1 x hx).trans Complex.ofReal_zero

/-- All analytic maps and coefficients in this test are determined
by the retained inputs. The finite Taylor extraction is taken on
the actual original and refined primitive occurrences.
Source: `04-calculus.tex:1091–1144`, `05-elimination.tex:1038–1051`,
`11-counting.tex:881–894`. -/
structure Fits (insertion : Retest.FlagInsertion m M) (sub : ℕ → ℕ) : Prop where
  free_preserved : ∀ i, node (F.freeNode i) = F'.freeNode (free i)
  exponent_coordinates : ∀ ν i,
    exponentCoordinates M (insertion.map (exponentOfCoordinates m ν)) (node i) = ν i
  exponent_zero_elsewhere : ∀ ν j, j ∉ range node →
    exponentCoordinates M (insertion.map (exponentOfCoordinates m ν)) j = 0
  inside : Z.realDomain ⊆ D.domain
  analytic : AnalyticOnNhd ℝ π Z.realDomain
  old : ∀ x ∈ Z.realDomain, π x ∈ C.domain
  scales : ∀ x ∈ Z.realDomain, ∀ i, C.scale (π x) i = D.scale x (node i)
  retained : ∀ x ∈ Z.realDomain, ∀ i, π x (Fin.natAdd n i) = x (Fin.natAdd N (free i))
  fixed : ∀ x ∈ Z.realDomain, ∀ j, π x (Fin.castAdd k j) = x (Fin.castAdd r (ord j))
  strict : StrictMono sub
  references : ∀ᶠ q in atTop, D.reference q ∈ Z.realDomain
  near : Tendsto (fun q => dist (π (D.reference q)) (C.reference (sub q))) atTop (𝓝 0)
  proj : AnalyticAt ℝ (fun x : Space N => x ∘ ord) b'
  base : b' ∘ ord = b
  arguments : ∀ x ∈ Z.realDomain, A.arguments (π x) = A'.arguments x
  invariance : ∀ (sign : Bool) (g : Space n → ℂ) (g' : Space N → ℂ)
    (hg : AnalyticAt ℝ g b) (hg' : AnalyticAt ℝ g' b'),
    (∀ x ∈ Z.realDomain, g (fun l => π x (Fin.castAdd k l)) =
      g' (fun l => x (Fin.castAdd r l))) →
    ∀ ν, ((retestExtraction insertion (fun t => t ∘ ord) proj base
      (fun _ => (zero (D := D) law ok).tree.array) (fun _ s γ _ => zero_series law ok s γ)
      (fun _ => Retest.CoefficientArray.constantHom m _ (ComplexOrdinaryGerm.ofFun g hg))).apply
        sign ν).germ =
      (Retest.CoefficientArray.constantHom M _ (ComplexOrdinaryGerm.ofFun g' hg')).coeff ν

/-- The diagram receives the exact passive increments and their
datum from the zero calculation on this refined occurrence.
Source: `04-calculus.tex:1091–1117,1121–1133`. -/
def diagram (insertion : Retest.FlagInsertion m M) (sub : ℕ → ℕ)
    (test : Fits A A' node free ord π law ok insertion sub) : PrimitiveRetest A A' where
  insertion := insertion
  oldNode := node
  oldFree := free
  free_preserved := test.free_preserved
  exponent_coordinates := test.exponent_coordinates
  exponent_zero_elsewhere := test.exponent_zero_elsewhere
  domain := Z.realDomain
  domain_open := Z.realDomain_open
  domain_inside := test.inside
  oldCoordinates := π
  coordinates_analytic := test.analytic
  old_admissible := test.old
  exact_scales := test.scales
  free_recovery := test.retained
  subsequence := sub
  strictMono := test.strict
  reference_domain := test.references
  perturbation := test.near
  ordinary := fun x => x ∘ ord
  ordinary_analytic := test.proj
  ordinary_base := test.base
  IncrementTag := fun _ => T
  increment := fun _ => zero (D := D) law ok
  increment_data := fun _ => (zero_law law ok).choose
  increment_strictly_positive := fun _ s γ _ => zero_series law ok s γ
  increment_covered := fun _ => zero_covered law ok
  increment_identity := by
    intro j x hx inside
    rw [zero_value law ok x hx,test.fixed x inside j]
    simp
  germ_invariance := test.invariance
  arguments_identity := test.arguments

variable {L : PrimitiveTable model} {word : List (Fin a)}
  {Q : PacketCore Tag F n b}

/-- The actual new word has the signed coefficients obtained from
the original operand by the diagram of this precise pair.
Source: `04-calculus.tex:1091–1105,1109–1117`, `11-counting.tex:881–894`. -/
theorem signed_extraction (insertion : Retest.FlagInsertion m M) (sub : ℕ → ℕ)
    (test : Fits A A' node free ord π law ok insertion sub)
    (old : L.Realized A word Q) (new : L.Realized A' word Z) :
    ∃ (X : Type) (c c' : X) (op : TaylorRetest
      (c := ({context := c',dimension := N,point := b'} : Retest.OrdinaryChart X))
      (m' := M) (pairedArrayInChart c Q.tree.array)),
      op.insertion = insertion ∧ op.ordinary.toFun = (fun t => t ∘ ord) ∧
      (∀ sign j ν, ((op.increment sign j).coeff ν).germ = 0) ∧
      ∀ sign ν, (op.apply sign ν).germ = (Z.tree.array sign).coeff ν := by
  let d := diagram A A' node free ord π law ok insertion sub test
  obtain ⟨X,c,c',op,embed,base,inc,leaf⟩ :=
    old.1.2 m n k M N r F F' b b' C D A A' d word
  rw [old.2.1,new.2.1]
  exact ⟨X,c,c',op,embed,base,fun sign j ν =>
    (inc sign j ν).trans (zero_series law ok sign ν),leaf⟩

def Possible : Prop :=
  ∃ (ok : (passiveZero D law).isSome) (e : Retest.FlagInsertion m M) (sub : ℕ → ℕ),
    Fits A A' node free ord π law ok e sub

#print axioms diagram
#print axioms signed_extraction

end PrimitiveProjection
end Hilbert16.CleanRoom
