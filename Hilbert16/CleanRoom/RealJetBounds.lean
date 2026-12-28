import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointWordRoom
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.ReverseWords
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorErrors
/-! # Finite mixed derivative bounds for the actual calculated positive operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include pos in
/-- Each finite request on a positive operand admits one fixed
ordinary radius on the original free anchors. The jets include
all independent free coordinates. Source: `04-calculus.tex:197–205,
356–402,561–605`, `05-elimination.tex:264–281,452–474`. -/
theorem jets_on_ball (order : ℕ) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ t ∈ ball c r,
      let x := Fin.append t (packetFreeInput (B.point a))
      x ∈ ((H.packet f).get ok).core.realDomain ∧
        ∀ j ≤ order, ‖iteratedFDeriv ℝ j (H.value f) x‖ ≤ D := by
  obtain ⟨r,C,hr,hC,all⟩ := H.words_on_ball f ok pos order
  let p := ((N+K : ℕ) : ℝ) + 1
  have large : 1 ≤ p := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp := lt_of_lt_of_le zero_lt_one large
  refine ⟨r,p ^ order * C,hr,by positivity,?_⟩
  filter_upwards [all] with a ha t ht
  obtain ⟨inside,jets⟩ := ha t ht
  refine ⟨inside,fun j hj => ?_⟩
  apply (norm_iteratedFDeriv_le_words (H.analytic_on_room f ok _ inside) j C hC.le
    (fun w h => jets w (h.le.trans hj))).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg (N+K)) (le_add_of_nonneg_right zero_le_one) j).trans
      (pow_le_pow_right₀ large hj)) hC.le

include pos in
/-- At fixed order and depth the whole differentiated approximation
works on an ordinary ball of the selected family. The width on the
right is the point's actual transverse coordinate. The proof uses
no lower bound for the value being differentiated.
Source: `05-elimination.tex:264–281,307–317,452–474`. -/
theorem reverse_on_ball (w : Fin N) (center : c w = 0)
    (J order requested : ℕ) (depth : order < J) (accuracy : requested + order ≤ J) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ t ∈ ball c r,
      let x := Fin.append t (packetFreeInput (B.point a))
      AnalyticAt ℝ (fun y => H.value (f.reverseTaylor w J) y -
        H.value f (transverseCenter (Fin.castAdd K w) y)) x ∧
      ∀ w' : List (Fin (N+K)), w'.length ≤ order →
        |ambientJet w' (fun y => H.value (f.reverseTaylor w J) y -
          H.value f (transverseCenter (Fin.castAdd K w) y)) x| ≤
          D * |x (Fin.castAdd K w)| ^ requested := by
  obtain ⟨r,C,hr,hC,all⟩ := H.jets_on_ball f ok pos (J + order)
  refine ⟨min r 1,(2 : ℝ) ^ order * C,lt_min hr zero_lt_one,by positivity,?_⟩
  filter_upwards [all] with a ha t ht
  intro x
  have unit : |x (Fin.castAdd K w)| ≤ 1 := by
    have d := (dist_le_pi_dist t c w).trans (lt_min_iff.mp (mem_ball.mp ht)).2.le
    simpa [x,Real.dist_eq,center] using d
  have inside (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      let y := coordinateLine (Fin.castAdd K w) x (-x (Fin.castAdd K w)) u
      y ∈ ((H.packet f).get ok).core.realDomain ∧
        ∀ j ≤ J + order, ‖iteratedFDeriv ℝ j (H.value f) y‖ ≤ C := by
    have old := (lt_min_iff.mp (mem_ball.mp ht)).1
    let v := Function.update t w ((1-u) * t w)
    have near : v ∈ ball c r := by
      apply mem_ball.mpr
      refine lt_of_le_of_lt ?_ old
      apply (dist_pi_le_iff (dist_nonneg : 0 ≤ dist t c)).mpr
      intro i
      by_cases eq : i = w
      · subst i
        simp only [v,Function.update_self,Real.dist_eq,center,sub_zero,abs_mul]
        have factor : |1-u| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) factor).trans (by
          simpa [Real.dist_eq,center] using dist_le_pi_dist t c w)
      · rw [show v i = t i from Function.update_of_ne eq _ _]
        exact dist_le_pi_dist t c i
    have same : coordinateLine (Fin.castAdd K w) x (-x (Fin.castAdd K w)) u =
        Fin.append v (packetFreeInput (B.point a)) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        by_cases eq : i = w
        · subst i
          simp [coordinateLine,x,v]
          ring
        · simp [coordinateLine,x,v,eq]
      | right i =>
        have ne : Fin.natAdd N i ≠ Fin.castAdd K w := by
          intro eq
          have sizes := congrArg Fin.val eq
          simp only [Fin.val_natAdd,Fin.val_castAdd] at sizes
          omega
        simp [coordinateLine,x,ne]
    rw [same]
    exact ha v near
  constructor
  · have analytic (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
      H.analytic_on_room f ok _ (inside u hu).1
    rw [H.reverse_value]
    apply analyticAt_reverseTaylorError (Fin.castAdd K w) J
    · simpa only [coordinateLine,zero_smul,add_zero] using analytic 0 (by simp)
    · simpa only [coordinateLine_to_center] using analytic 1 (by simp)
  intro w' length
  refine (H.reverse_word_bound f ok w w' J requested (by omega) (by omega) x C hC.le unit
    (fun u hu => (inside u hu).1)
    (fun j hj u hu => (inside u hu).2 j (by omega))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) length) (by positivity)

#print axioms jets_on_ball
#print axioms reverse_on_ball

end Hilbert16.CleanRoom.StageHistory
