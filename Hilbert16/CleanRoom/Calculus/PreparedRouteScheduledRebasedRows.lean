import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFlagRebase
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RowGerm
/-! # The inserted background rows of the earlier primitive test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {m n k l M N K : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  {G : FlagSignature M K} {O₀ : OrdinaryFlag G N}

private theorem fresh_of_same_embedding {a b d : ℕ} (size : a = b)
    {g : Fin d ↪o Fin a} {f : Fin d ↪o Fin b} (same : HEq g f)
    {i : Fin b} {j : Fin a} (eq : j.val = i.val) (fresh : i ∉ range f) :
    j ∉ range g := by
  subst a
  rw [eq_of_heq same, Fin.ext eq]
  exact fresh

/-- Only the newest inserted rows are compared to this expansion.
The primitive test may also include previous insertions.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
structure ScheduledRebasedRows (S : FlagSaturation O) (U : FlagSaturation O₀) : Prop where
  scales : U.scaleCount = S.scaleCount
  frees : U.freeCount = S.freeCount
  signature : HEq U.signature S.signature
  size : S.ordinaryCount - n ≤ U.ordinaryCount
  center : ∀ i : Fin U.ordinaryCount, i.val < S.ordinaryCount - n → U.flag.ordinaryLimit i = 0
  fresh : ∀ (i : Fin S.scaleCount) (j : Fin U.scaleCount),
    i ∉ range S.oldNode → j.val = i.val → j ∉ range U.oldNode
  rows : ∀ (i : Fin S.scaleCount) (j : Fin U.scaleCount),
    i ∉ range S.oldNode → i ∉ range S.signature.freeNode → j.val = i.val →
    ∃ h : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ h 0 ∧
      (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
        S.flag.backgroundValue i (Fin.append u z) = h (FloorPlan.additions S u)) ∧
      (∀ᶠ a in atTop, S.flag.sequence.background a i = h (FloorPlan.additions S (S.flag.ordinary a))) ∧
      ∀ᶠ u in 𝓝 U.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ U.flag.chart →
        U.flag.backgroundValue j (Fin.append u z) =
          h (fun t : Fin (S.ordinaryCount - n) => u ⟨t.val, by omega⟩)

theorem ScheduledFlagRebase.rebased_rows {earlier : OrdinaryFlag F l} {clock : ℕ → ℕ}
    {S : FlagSaturation O} {f : Fin k ↪o Fin S.freeCount} (R : ScheduledFlagRebase S f earlier clock) :
    ScheduledRebasedRows S R.test := by
  have size := R.size
  refine ⟨R.scales, R.frees, R.signature, by omega, ?_, ?_, ?_⟩
  · intro i small
    apply R.legal.2.2.2.1
    rintro ⟨j, rfl⟩
    rw [R.legal.2.2.1] at small
    omega
  · exact fun _ _ fresh eq => fresh_of_same_embedding R.scales R.nodes eq fresh
  · exact fun i j fresh dep eq =>
      R.rows i j fresh dep eq (fresh_of_same_embedding R.scales R.nodes eq fresh)

/-- A further rebase keeps its new row functions also when viewed
as a single extension of the primitive flag. -/
theorem ScheduledRebasedRows.comp {U : FlagSaturation O₀} {O' : OrdinaryFlag U.signature n}
    {S : FlagSaturation O'} {D : FlagSaturation U.flag} (r : ScheduledRebasedRows S D) :
    ScheduledRebasedRows S (prepared_compose_saturation U D) := by
  refine ⟨r.scales, r.frees, r.signature, r.size, r.center, ?_, r.rows⟩
  intro i j fresh eq
  rintro ⟨l, hl⟩
  exact r.fresh i j fresh eq ⟨U.oldNode l, hl⟩

#print axioms ScheduledFlagRebase.rebased_rows
#print axioms ScheduledRebasedRows.comp

end Hilbert16.CleanRoom.Route
