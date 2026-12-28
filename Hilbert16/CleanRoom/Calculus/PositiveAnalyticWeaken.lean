import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
/-! # Sources along a weakening of the request

A test weakened to a smaller request with the same backstep keeps its geometry, its path and its
working anchor; only demands are forgotten. A demand of the smaller request is one of the larger,
so the paid regions of the weakened test lie in those of the test, at a stronger threshold. A
supported source of an evaluation is one of the weakened evaluation, with the same value, cost
and constants; a source decomposition of an evaluation is one of the weakened evaluation.
Source: `03-separation.tex:91–147,174–205`, `04-calculus.tex:34–42,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R O : PacketRequest m n k b} (h : R.Refines O)

/-! ## Demands and paid regions -/

section Demands

variable {T : PacketTest F n b O}

theorem mainDemandAt_weaken {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).MainDemandAt R sign α z) : T.MainDemandAt O sign α z := by
  rcases PacketTest.mainDemandAt_mono (T := T) (T.ownerRegion_weaken_subset h) hd with
    ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, h.1 hl, hz⟩
  · exact Or.inr ⟨v, h.2.2.2.1 v hv, hrest⟩

theorem mainLossDemandAt_weaken {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).MainLossDemandAt R sign α z) : T.MainLossDemandAt O sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_weaken h hd)
  · exact Or.inr ⟨ht, h.1 hl⟩

theorem backgroundDemandAt_weaken {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).BackgroundDemandAt R l sign α z) : T.BackgroundDemandAt O l sign α z := by
  obtain ⟨v, hv, hrest⟩ :=
    PacketTest.backgroundDemandAt_mono (T := T) (T.ownerRegion_weaken_subset h) hd
  exact ⟨v, h.2.2.2.1 v hv, hrest⟩

theorem admittedRegion_weaken {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) (sign : Bool) (j : Fin m)
    (r : PacketRegion) :
    (T.weaken h).admittedRegion H₁ sign j r ⊆ T.admittedRegion H₀ sign j r :=
  PacketTest.admittedRegion_mono ((T.ownerRegion_weaken_subset h) _ _ _)
    (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _) hready

/-- The paid region of an atom on the weakened test lies in its paid region on the test. -/
theorem sourceRegion_weaken {C' : PacketCore Tag F n b} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {sign : Bool} {j : Fin m}
    {a : PacketAtom C'} :
    (T.weaken h).sourceRegion H₁ sign j a ⊆ T.sourceRegion H₀ sign j a := by
  intro z hz
  refine ⟨admittedRegion_weaken h hready sign j .band hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_weaken h hd
  | backgroundRaw l sign α => exact backgroundDemandAt_weaken h hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

end Demands

/-! ## Sources and decompositions -/

section Sources

variable (hB : R.backstep = O.backstep) {T : PacketTest F n b O} {C' : PacketCore Tag F n b}
  (E : PacketEvaluation C' T)

include hB in
theorem mechanism_region_weaken (sign : Bool) {j : Fin m} (μ : SourceMechanism C' j) :
    μ.region (E.weaken h) sign = μ.region E sign := by
  cases μ with
  | cutoff => rfl
  | join i _ =>
    change ((T.weaken h).geometry.room sign i).collar = (T.geometry.room sign i).collar
    rw [T.weaken_room_of_backstep h hB]

theorem mechanism_baseline_weaken (sign : Bool) {j : Fin m} (μ : SourceMechanism C' j) :
    μ.baseline sign (T.weaken h) = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

/-- A supported source of an evaluation is one of the weakened evaluation, at a stronger
threshold. -/
def sourceWeaken {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) (src : PacketSource E sign j H₀) :
    PacketSource (E.weaken h) sign j H₁ where
  mechanism := src.mechanism
  value := src.value
  support := by
    rw [mechanism_region_weaken h hB E]
    exact src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [mechanism_baseline_weaken h]
    exact src.cost_comparison z (T.weaken_domain_subset h hz) (hready _ hr) hv
  cost_positive := fun z hz hr hv =>
    src.cost_positive z (T.weaken_domain_subset h hz) (hready _ hr) hv
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hr => src.estimate z (T.weaken_domain_subset h hz) (hready _ hr)

include hB in
theorem atom_domain_weaken (a : PacketAtom C') : a.domain (E.weaken h) = a.domain E := by
  cases a with
  | background sign l i =>
    change ((T.weaken h).geometry.room sign l).domain = (T.geometry.room sign l).domain
    rw [T.weaken_room_of_backstep h hB]
  | logarithm sign l i =>
    change ((T.weaken h).geometry.room sign l).domain = (T.geometry.room sign l).domain
    rw [T.weaken_room_of_backstep h hB]
  | _ => rfl

theorem atom_defect_weaken (a : PacketAtom C') (word : List (ComplexDerivativeSlot (n + k)))
    (dir : DefectDirection (n + k)) :
    liftedDefect (a.evaluation (E.weaken h)) word dir = liftedDefect (a.evaluation E) word dir := by
  cases a <;> rfl

/-- A source decomposition of an evaluation is one of the weakened evaluation, at a stronger
threshold. -/
def decompositionWeaken {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {a : PacketAtom C'}
    {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    (D : SourceDecomposition E sign j a word dir H₀) :
    SourceDecomposition (E.weaken h) sign j a word dir H₁ where
  count := D.count
  source := fun q => sourceWeaken h hB E hready (D.source q)
  atom_domain := by
    rw [atom_domain_weaken h hB E a]
    exact (sourceRegion_weaken h hready).trans D.atom_domain
  exact_sum := fun z hz => by
    rw [atom_defect_weaken h E a word dir]
    exact D.exact_sum z (sourceRegion_weaken h hready hz)
  root_count := D.root_count

/-- A source decomposition of a raw on the test gives, at every point of its paid region on the
test, the defect of the weakened raw as the sum of the weakened sources. -/
theorem raw_defect_weaken_sum {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {α : PacketLabel m}
    {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    (D : SourceDecomposition E sign j (.raw sign α) word dir H₀) {z : ℂ}
    (hz : z ∈ T.sourceRegion H₀ sign j (PacketAtom.raw sign α : PacketAtom C')) :
    liftedDefect ((E.weaken h).raw sign α) word dir z =
      ∑ q, (sourceWeaken h hB E hready (D.source q)).value z :=
  D.exact_sum z hz

end Sources

#print axioms sourceRegion_weaken
#print axioms decompositionWeaken
#print axioms raw_defect_weaken_sum

end Hilbert16.CleanRoom.PositiveAnalytic
