import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.CleanRoom.ZeroDimensional
import Hilbert16.CleanRoom.Direction
/-! # The eligible flag of a signed transverse promotion -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- Choose the sign and the numerical magnitude on the same strict
clock before building any saturation. Source: `05-elimination.tex:103–155`. -/
theorem prepared_signed_width (v : ℕ → ℝ)
    (zero : Tendsto v atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, v a ≠ 0) :
    ∃ (sign : Bool) (s : ℕ → ℕ) (strict : StrictMono s) (δ : NumericalWidth),
      ∀ a, v (s a) = lateralSign sign * δ.value a := by
  obtain ⟨sign, s₀, strict₀, signed⟩ := signed_nonzero_subsequence v ne
  have zeroAbs := (zero.comp strict₀.tendsto_atTop).abs
  have eventuallySmall := zeroAbs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
  obtain ⟨N, small⟩ := eventually_atTop.mp eventuallySmall
  let t (a : ℕ) := a + N
  have strictT : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let s := s₀ ∘ t
  have strict : StrictMono s := strict₀.comp strictT
  have nonzero (a : ℕ) : 0 < |v (s a)| :=
    abs_pos.mpr fun h => (signed (t a)).ne' (by change lateralSign sign * v (s a) = 0; rw [h, mul_zero])
  let δ : NumericalWidth :=
    ⟨fun a => |v (s a)|, nonzero, fun a => (small _ (Nat.le_add_left _ _)).le,
      by simpa only [abs_zero, Function.comp_apply] using (zero.comp strict.tendsto_atTop).abs⟩
  have recover (a : ℕ) : v (s a) = lateralSign sign * δ.value a := by
    have h : 0 < lateralSign sign * v (s a) := signed (t a)
    change v (s a) = lateralSign sign * |v (s a)|
    cases sign
    · have negative : v (s a) < 0 := by simpa [lateralSign] using h
      simp [lateralSign, abs_of_neg negative]
    · have positive : 0 < v (s a) := by simpa [lateralSign] using h
      simp [lateralSign, abs_of_pos positive]
  exact ⟨sign, s, strict, δ, recover⟩

end Hilbert16.CleanRoom.Route
