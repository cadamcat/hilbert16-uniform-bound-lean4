import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphFreeInputs
/-! # The real flag rates on a common comparison ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P Q : FreePath F} {a : ℝ}

/-- The triangular flag recursion determines all real reference logarithms on the
common ray. Smoothness includes the log values at its left endpoint.
Source: `02-flags.tex:33–49,288–364`; `04-calculus.tex:52–77,795–811`. -/
theorem referenceLog_eqOn_ray (left : P.start ≤ a) (right : Q.start ≤ a)
    (free : P.freeLog = Q.freeLog) (background : EqOn P.referenceBackground Q.referenceBackground (Ioi a))
    (j : Fin m) : EqOn (P.referenceLog j) (Q.referenceLog j) (Ici a) := by
  have strict (u : ℝ) (past : a < u) (j : Fin m) : P.referenceLog j u = Q.referenceLog j u := by
    have all : ∀ d : ℕ, ∀ i : Fin m, m - i.val = d → P.referenceLog i u = Q.referenceLog i u := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro i depth
        by_cases independent : i ∈ Set.range F.freeNode
        · obtain ⟨l, rfl⟩ := independent
          rw [P.free_agreement l u (left.trans_lt past), Q.free_agreement l u (right.trans_lt past), free]
        · rw [P.dependent_agreement i u (left.trans_lt past) independent,
            Q.dependent_agreement i u (right.trans_lt past) independent, background past]
          congr 1
          apply Finset.sum_congr rfl
          intro l _
          by_cases kept : i < l
          · have bound : m - l.val < d := by
              change i.val < l.val at kept
              have below := l.isLt
              omega
            rw [ih (m - l.val) bound l rfl]
          · simp only [F.triangular i l (le_of_not_gt kept), zero_mul]
    exact all _ j rfl
  rw [← closure_Ioi]
  exact (show EqOn (P.referenceLog j) (Q.referenceLog j) (Ioi a) from fun u hu => strict u hu j).closure
    (P.referenceLog_smooth j).continuous (Q.referenceLog_smooth j).continuous

/-- A real comparison, including the speed at the endpoint, depends on the
reference logarithms on the closed ray and the common anchor.
Source: `02-flags.tex:288–364`; `04-calculus.tex:52–77`. -/
theorem rateExpression_eqOn_ray (log : ∀ j, EqOn (P.referenceLog j) (Q.referenceLog j) (Ici a))
    (anchor : P.anchor = Q.anchor) (e : RateExpression m) : EqOn (e.eval P) (e.eval Q) (Ici a) := by
  induction e with
  | constant c => intro u _; rfl
  | logarithm j => exact log j
  | scale j => intro u hu; simp only [RateExpression.eval, FreePath.scale, log j hu]
  | speed j =>
      intro u hu
      have unique := uniqueDiffOn_Ici a u hu
      have left := ((P.referenceLog_smooth j).differentiable (by simp) u).derivWithin unique
      have right := ((Q.referenceLog_smooth j).differentiable (by simp) u).derivWithin unique
      simp only [RateExpression.eval, FreePath.rate, ← left, ← right]
      exact derivWithin_congr (log j) (log j hu)
  | add v w hv hw => intro u hu; simp only [RateExpression.eval, hv hu, hw hu]
  | mul v w hv hw => intro u hu; simp only [RateExpression.eval, hv hu, hw hu]
  | inv v hv => intro u hu; simp only [RateExpression.eval, hv hu]
  | exp v hv => intro u hu; simp only [RateExpression.eval, hv hu]
  | log v hv => intro u hu; simp only [RateExpression.eval, hv hu]
  | sinceAnchor => intro u _; simp only [RateExpression.eval, anchor]

variable {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)} {far : RateThreshold m}

/-- On the served real ray inside the old source, the comparison and the reference
give identical values for every named threshold, including anchor clocks.
Source: `04-calculus.tex:46–77,795–811,839–855`. -/
theorem GraphEvaluationFamily.ready_iff_on_actual_ray (B : GraphEvaluationFamily oldSource oldFree A far)
    (i : ι) (source : ∀ u, (B.actual.test i).workingAnchor - W.backstep < u →
      packetRealSourcePath (A.test i) u ∈ oldSource)
    {u : ℝ} (onRay : (B.actual.test i).workingAnchor - W.backstep ≤ u) (H : RateThreshold m) :
    H.Ready (B.actual.test i).path u ↔ H.Ready (A.test i).path u := by
  have aStart := (B.actual.test i).path_backstep
  have rStart := (A.test i).path_backstep.trans (B.reference_late i le_rfl)
  have bg : EqOn (B.actual.test i).path.referenceBackground (A.test i).path.referenceBackground
      (Ioi ((B.actual.test i).workingAnchor - W.backstep)) := fun v hv =>
    B.real_background_eq i v (B.reference_late i hv.le) (source v hv)
  have log := referenceLog_eqOn_ray aStart rStart (B.freeLog_eq_global i) bg
  have same (e : RateExpression m) : e.eval (B.actual.test i).path u = e.eval (A.test i).path u :=
    rateExpression_eqOn_ray log (B.free_anchor_eq i) e onRay
  constructor
  · intro h e he
    rw [← same e.1]
    exact h e he
  · intro h e he
    rw [same e.1]
    exact h e he

#print axioms referenceLog_eqOn_ray
#print axioms rateExpression_eqOn_ray
#print axioms GraphEvaluationFamily.ready_iff_on_actual_ray

end Hilbert16.CleanRoom
