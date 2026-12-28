import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorWordErrors
/-! # Independent jets of the actual reverse Taylor comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (w : Fin N)

/-- The corrected expression and its center value are functions
of all the independent variables, including passive records.
Each further coordinate derivative costs at most one Taylor
degree, independent of the chosen depth.
Source: `05-elimination.tex:264–281,307–317,452–474`. -/
theorem reverse_word_bound (word : List (Fin (N+K))) (J requested : ℕ)
    (depth : word.length < J) (accuracy : requested + word.length ≤ J)
    (x : Space (N+K)) (D : ℝ) (positive : 0 ≤ D) (small : |x (Fin.castAdd K w)| ≤ 1)
    (segment : ∀ t ∈ Icc (0 : ℝ) 1, coordinateLine (Fin.castAdd K w) x
      (-x (Fin.castAdd K w)) t ∈ ((H.packet f).get ok).core.realDomain)
    (jets : ∀ l ≤ J + word.length, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ l (H.value f)
        (coordinateLine (Fin.castAdd K w) x (-x (Fin.castAdd K w)) t)‖ ≤ D) :
    |ambientJet word (fun y =>
      H.value (f.reverseTaylor w J) y - H.value f (transverseCenter (Fin.castAdd K w) y)) x| ≤
        (2 : ℝ) ^ word.length * (D * |x (Fin.castAdd K w)| ^ requested) := by
  let slot := Fin.castAdd K w
  have analytic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    H.analytic_on_room f ok _ (segment t ht)
  have current : AnalyticAt ℝ (H.value f) x := by
    simpa only [coordinateLine,zero_smul,add_zero] using analytic 0 (by simp)
  have centered : AnalyticAt ℝ (H.value f) (transverseCenter slot x) := by
    simpa only [slot,coordinateLine_to_center] using analytic 1 (by simp)
  rw [H.reverse_value]
  apply abs_ambientJet_reverseTaylorError_le slot word J depth.le _ current centered
  intro v hv L lo hi
  have pos : 0 < L := by omega
  have err := reverseTaylor_error_on_segment (x := x) (f := ambientJet v (H.value f))
    slot L pos D (fun t ht => analyticAt_ambientJet (analytic t ht) v)
    (fun t ht => (norm_iteratedFDeriv_ambientJet_le (analytic t ht) v L).trans
      (jets (L + v.length) (by omega) t ht))
  exact err.trans ((div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos (L-1))).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg _) small (by omega)) positive))

#print axioms reverse_word_bound

end Hilbert16.CleanRoom.StageHistory
