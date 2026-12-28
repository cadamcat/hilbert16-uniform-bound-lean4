import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Every actual mixed solution is the chosen passage

A solution of the undamped mixed equation with the admitted input never
reaches the edge of the state disk: on every initial interval where it stays
inside, the variation bound keeps it within a quarter-gap of the input radius.
A continuity induction then places it in the disk, where uniqueness applies.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Continuity induction: a continuous function that starts below `R` and is
bounded by `R' < R` on every initial interval where it stays below `R`
never reaches `R`. -/
theorem stays_below {g : ℝ → ℝ} {R R' : ℝ} (hRR : R' < R) (hg : ContinuousOn g (Icc 0 1))
    (h0 : g 0 < R)
    (hstep : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 b, g t < R) → ∀ t ∈ Icc 0 b, g t ≤ R') :
    ∀ t ∈ Icc (0 : ℝ) 1, g t < R := by
  by_contra hcon
  push Not at hcon
  set S : Set ℝ := Icc 0 1 ∩ g ⁻¹' Ici R with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := hcon
    exact ⟨t, ht, hgt⟩
  have hSclosed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf S with ht₀
  have ht₀S : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have ht₀pos : 0 < t₀ := by
    rcases lt_or_eq_of_le ht₀S.1.1 with h | h
    · exact h
    · exfalso
      have : R ≤ g t₀ := ht₀S.2
      rw [← h] at this
      linarith
  have hbelow : ∀ t ∈ Ico (0 : ℝ) t₀, g t < R := by
    intro t ht
    by_contra hge
    push Not at hge
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀S.1.2⟩, hge⟩
    have := csInf_le hSbdd htS
    linarith [ht.2]
  have hle : ∀ t ∈ Ico (0 : ℝ) t₀, g t ≤ R' := by
    intro t ht
    have hb : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀S.1.2⟩
    exact hstep t hb (fun t' ht' => hbelow t' ⟨ht'.1, lt_of_le_of_lt ht'.2 ht.2⟩) t
      ⟨ht.1, le_rfl⟩
  -- the limit from the left
  have hcont : ContinuousWithinAt g (Ico 0 t₀) t₀ :=
    (hg t₀ ht₀S.1).mono (fun t ht => ⟨ht.1, ht.2.le.trans ht₀S.1.2⟩)
  have hmem : t₀ ∈ closure (Ico (0 : ℝ) t₀) := by
    rw [closure_Ico ht₀pos.ne]
    exact ⟨ht₀pos.le, le_rfl⟩
  have hlim : g t₀ ≤ R' := by
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hle)
  have : R ≤ g t₀ := ht₀S.2
  linarith

namespace MixedRoom

variable {S : MixedSpec} (M : MixedRoom S)

/-- Every solution with the admitted input is the chosen passage. -/
theorem actual_unique (x : MixedPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (mixedField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hz0 := (undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx).2.2.2.2.2.2.2.1
  have hgc : ContinuousOn (fun t => |y t - S.stateCenter|) (Icc 0 1) := fun t ht =>
    ((hy t ht).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  have hR' : M.inRad + (S.stateRadius - M.inRad) / 4 < S.stateRadius := by
    linarith [M.inRad_small]
  have hroom := stays_below hR' hgc (by show |y 0 - S.stateCenter| < S.stateRadius; rw [hy0]; linarith [M.inRad_small])
    (fun b hb hin t ht => by
      have hvar := mixed_solution_variation S M.amp M.inRad M.pSlack M.maxSlope M.amp_pos
        M.amp_small M.pSlack_small x hx b hb.2 y (fun t => mixedField S x t (y t))
        (fun t ht => hy t ⟨ht.1, ht.2.trans hb.2⟩) (fun t ht => ⟨y t, hin t ht, le_rfl⟩) t ht
      have h1 := hvar.trans M.variation
      rw [hy0] at h1
      calc |y t - S.stateCenter|
          ≤ |y t - mixedInput S.left.count S.right.count S.ordinaryDimension x| +
            |mixedInput S.left.count S.right.count S.ordinaryDimension x - S.stateCenter| :=
            abs_sub_le _ _ _
        _ ≤ (S.stateRadius - M.inRad) / 4 + M.inRad := add_le_add h1 hz0.le
        _ = M.inRad + (S.stateRadius - M.inRad) / 4 := by ring)
  exact M.solution_unique x hx y hy0 hroom hy

end MixedRoom

#print axioms stays_below
#print axioms MixedRoom.actual_unique

end Hilbert16.TerminalAnnuli
