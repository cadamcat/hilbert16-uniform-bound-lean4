import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Exact source transport on a common independent packet test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {A : PacketEvaluation Q T} {j : Fin m}
  {H : RateThreshold m} {sign : Bool}

/-- The same cutoff or join mechanism on the original common frame.
Its comparison cost depends only on the owning flag and the input path. -/
def SourceMechanism.mapCutoffs (f : Q.Cutoff → C.Cutoff) :
    SourceMechanism Q j → SourceMechanism C j
  | .cutoff rule node early dep childLater cosine later =>
    .cutoff (f rule) node early dep childLater cosine later
  | .join node early => .join node early

@[simp] theorem SourceMechanism.mapCutoffs_baseline (f : Q.Cutoff → C.Cutoff)
    (M : SourceMechanism Q j) : (M.mapCutoffs f).baseline sign T = M.baseline sign T := by
  cases M with
  | join => rfl
  | cutoff rule node early dep childLater cosine later => cases cosine <;> rfl

/-- A fixed active cutoff occurrence belongs to the corresponding original
context cutoff whenever its actual evaluated domain and nonzero jet are
retained. A join occurrence is already common. -/
theorem SourceMechanism.mapCutoffs_region (f : Q.Cutoff → C.Cutoff)
    (covered : ∀ rule z, z ∈ A.cutoffDomain rule →
      (∃ slot : ComplexDerivativeSlot (n+k), (A.cutoff rule).jet [slot] z ≠ 0) →
      z ∈ E.cutoffDomain (f rule) ∧
        ∃ slot : ComplexDerivativeSlot (n+k), (E.cutoff (f rule)).jet [slot] z ≠ 0)
    (M : SourceMechanism Q j) : M.region A sign ⊆ (M.mapCutoffs f).region E sign := by
  cases M with
  | join => exact Subset.rfl
  | cutoff rule node early dep childLater cosine later =>
    exact fun z hz => covered rule z hz.1 hz.2

/-- On one actual retained test, transporting a source with identical
support and cost mechanism preserves its entire value, cost and precision. -/
def PacketSource.mapCutoffs (f : Q.Cutoff → C.Cutoff)
    (covered : ∀ rule z, z ∈ A.cutoffDomain rule →
      (∃ slot : ComplexDerivativeSlot (n+k), (A.cutoff rule).jet [slot] z ≠ 0) →
      z ∈ E.cutoffDomain (f rule) ∧
        ∃ slot : ComplexDerivativeSlot (n+k), (E.cutoff (f rule)).jet [slot] z ≠ 0)
    (S : PacketSource A sign j H) : PacketSource E sign j H where
  __ := S
  mechanism := S.mechanism.mapCutoffs f
  support := S.support.trans (SourceMechanism.mapCutoffs_region f covered S.mechanism)
  cost_comparison := fun z hz ready active => by
    rw [SourceMechanism.mapCutoffs_baseline f]
    exact S.cost_comparison z hz ready active

/-- Outside every original cutoff derivative occurrence and earlier join
collar, every source term on that frame vanishes. -/
theorem PacketSource.zero_off_contextSources (S : PacketSource E sign j H) (z : ℂ)
    (cutoffs : ∀ c : C.Cutoff, z ∈ E.cutoffDomain c →
      ∀ slot : ComplexDerivativeSlot (n+k), (E.cutoff c).jet [slot] z = 0)
    (joins : ∀ l : Fin m, l < j → z ∉ (T.geometry.room sign l).collar) : S.value z = 0 := by
  by_contra active
  have covered := S.support (Function.mem_support.mpr active)
  cases mech : S.mechanism with
  | cutoff c node early dep later cosine hc =>
    rw [mech] at covered
    obtain ⟨domain,slot,nonzero⟩ := covered
    exact nonzero (cutoffs c domain slot)
  | join l early =>
    rw [mech] at covered
    exact joins l early covered

variable {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
  {L : LaterTailEvaluation V E} {α : Space j.val}
  {word : List (ComplexDerivativeSlot (n+k))} {direction : DefectDirection (n+k)}

/-- A genuine later-tail defect has support only on retained context
sources. This identifies the source coverage that must be established
when importing the actual factors of another frame member. -/
theorem LaterTailSources.defect_zero_off_contextSources
    (S : LaterTailSources L sign j α word direction H) {z : ℂ}
    (ready : z ∈ T.mainRegion R H sign j α)
    (cutoffs : ∀ c : C.Cutoff, z ∈ E.cutoffDomain c →
      ∀ slot : ComplexDerivativeSlot (n+k), (E.cutoff c).jet [slot] z = 0)
    (joins : ∀ l : Fin m, l < j → z ∉ (T.geometry.room sign l).collar) :
    liftedDefect (L.raw sign ⟨j.castSucc,α⟩) word direction z = 0 := by
  rw [S.exact_sum z ready]
  apply Finset.sum_eq_zero
  intro i _
  exact (S.source i).zero_off_contextSources z cutoffs joins

#print axioms PacketSource.mapCutoffs
#print axioms LaterTailSources.defect_zero_off_contextSources

end Hilbert16.Blueprint
