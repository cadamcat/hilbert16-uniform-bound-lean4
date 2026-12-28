import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-! # Formulas and sources on source-restricted derivative domains

Source: 03-separation.tex:174–205; 04-calculus.tex:95–127,407–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W O : PacketRequest m n k b}
  {T : PacketTest F n b O}

/-- Restrict a formula without changing its representatives or its jet.
Only the domains of the raw atoms need additional source coverage. -/
def derivativeSourceIntersection_formula (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (hbg : ∀ l sign α, E.backgroundRawDomain l sign α ⊆
      source.backgroundRawDomain l sign α)
    {f : PacketFormula Q} {D : Set ℂ} (V : FormulaEvaluation E f D)
    (hraw : ∀ sign α, PacketAtom.raw sign α ∈ f.atoms → D ⊆ source.domain sign α) :
    FormulaEvaluation (derivativeSourceIntersection h source E) f D where
  atom_domains := by
    intro a ha z hz
    cases a with
    | raw sign α => exact ⟨V.atom_domains _ ha hz, hraw sign α ha hz⟩
    | backgroundRaw l sign α =>
      exact ⟨V.atom_domains _ ha hz, hbg l sign α (V.atom_domains _ ha hz)⟩
    | background sign j l => exact V.atom_domains _ ha hz
    | logarithm sign j l => exact V.atom_domains _ ha hz
    | cutoff c => exact V.atom_domains _ ha hz
  jet := V.jet
  local_formula := by
    intro z hz
    simpa only [derivativeSourceIntersection_atom_lift] using V.local_formula z hz

/-- Use both finite lists of comparisons for the intersection.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def intersectionThreshold (H J : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons ++ J.comparisons⟩

/-- The common comparisons include the output comparisons.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem intersectionReady_left {H J : RateThreshold m} {P : FreePath F} {u : ℝ}
    (ready : (intersectionThreshold H J).Ready P u) : H.Ready P u :=
  fun e he => ready e (List.mem_append_left _ he)

/-- The common comparisons include the source comparisons.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem intersectionReady_right {H J : RateThreshold m} {P : FreePath F} {u : ℝ}
    (ready : (intersectionThreshold H J).Ready P u) : J.Ready P u :=
  fun e he => ready e (List.mem_append_right _ he)

/-- The original preparation has paid at least as long a backward segment
as the output request. Source: 03-separation.tex:91–112,1380–1392 and
04-calculus.tex:46–77,95–109. -/
theorem intersectionSourceWindow (h : W.Refines O) {H J : RateThreshold m} {u : ℝ}
    (time : (T.weaken h).InWindow (intersectionThreshold H J) u) : T.InWindow J u :=
  ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans time.1, intersectionReady_right time.2⟩

/-- Only the earlier comparison list is needed to reuse the original bounds.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem intersectionRegion_left {H J : RateThreshold m} {sign : Bool} {j : Fin m}
    {r : PacketRegion} :
    T.admittedRegion (intersectionThreshold H J) sign j r ⊆ T.admittedRegion H sign j r :=
  fun _ hz => ⟨hz.1, hz.2.1, intersectionReady_left hz.2.2⟩

/-- Cutoff and join sources keep their supported regions, functions and
costs on the common interval. Source: 03-separation.tex:174–205 and
04-calculus.tex:95–109,407–429. -/
def derivativeSourceIntersection_source (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    {sign : Bool} {j : Fin m} {H : RateThreshold m} (J : RateThreshold m)
    (P : PacketSource E sign j H) :
    PacketSource (derivativeSourceIntersection h source E) sign j (intersectionThreshold H J) where
  mechanism := P.mechanism
  value := P.value
  support := by
    have hr : P.mechanism.region (derivativeSourceIntersection h source E) sign =
        P.mechanism.region E sign := by cases P.mechanism <;> rfl
    rw [hr]
    exact P.support
  cost := P.cost
  costLower := P.costLower
  costLower_positive := P.costLower_positive
  cost_comparison z hz hr := P.cost_comparison z hz (intersectionReady_left hr)
  cost_positive z hz hr := P.cost_positive z hz (intersectionReady_left hr)
  prefactor := P.prefactor
  prefactor_positive := P.prefactor_positive
  precision := P.precision
  precision_positive := P.precision_positive
  estimate z hz hr := P.estimate z hz (intersectionReady_left hr)

/-- Each main source is used on its actual owning region. A background
source keeps the same raw domain by the evaluation certificate.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeSourceIntersection_source_object (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (hbg : ∀ l sign α, E.backgroundRawDomain l sign α ⊆
      source.backgroundRawDomain l sign α)
    {sign : Bool} {j : Fin m} {a : PacketAtom Q} {H J : RateThreshold m}
    (covered : ∀ z : ℂ, T.InWindow J z.re → T.CoverAt source.domain source.backgroundRawDomain z)
    (ha : RequestedSourceObject W sign j a)
    (hd : (T.weaken h).sourceRegion H sign j a ⊆ a.domain E) :
    (T.weaken h).sourceRegion (intersectionThreshold H J) sign j a ⊆
      a.domain (derivativeSourceIntersection h source E) := by
  intro z hz
  have old := hd ⟨intersectionRegion_left hz.1, hz.2⟩
  rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact ⟨old, ((covered z (intersectionSourceWindow h hz.1.2)).weaken h).1 sign _ hz.2⟩
  · exact old
  · exact ⟨old, hbg l sign _ old⟩

/-- The same finite source list gives the exact sum on the smaller region.
Source: 03-separation.tex:174–205 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceIntersection_decomposition (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (hbg : ∀ l sign α, E.backgroundRawDomain l sign α ⊆
      source.backgroundRawDomain l sign α)
    {sign : Bool} {j : Fin m} {a : PacketAtom Q} {J : RateThreshold m}
    (covered : ∀ z : ℂ, T.InWindow J z.re → T.CoverAt source.domain source.backgroundRawDomain z)
    (ha : RequestedSourceObject W sign j a)
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (P : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition (derivativeSourceIntersection h source E) sign j a word direction
      (intersectionThreshold H J) where
  count := P.count
  source := fun q => derivativeSourceIntersection_source h source E J (P.source q)
  atom_domain := derivativeSourceIntersection_source_object h source E hbg covered ha P.atom_domain
  exact_sum := by
    intro z hz
    have old := P.exact_sum z ⟨intersectionRegion_left hz.1, hz.2⟩
    cases a <;> exact old
  root_count := P.root_count

private theorem derivativeFormula_mem_sum (a : PacketAtom Q) (fs : List (PacketFormula Q)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

/-- Background transitions, their arbitrary-prefix versions and ordinary
normalizations contain no main raw atom. -/
theorem derivativeFormula_no_main_raw (sign s : Bool) (j : Fin m) (α : PacketLabel m)
    (l : Fin m) (β : Space j.val) (terms : List ℝ) (ν : Space m) :
    PacketAtom.raw s α ∉ (PacketFormula.backgroundTransition (C := Q) l sign j terms).atoms ∧
    PacketAtom.raw s α ∉
      (PacketFormula.backgroundLabelTransition (C := Q) l sign j β terms).atoms ∧
    PacketAtom.raw s α ∉ (PacketFormula.normalization (C := Q) sign j ν).atoms := by
  simp [PacketFormula.backgroundTransition, PacketFormula.backgroundLabelTransition,
    PacketFormula.normalization, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, derivativeFormula_mem_sum]

end Hilbert16.InversePackets.DatumEstimates
