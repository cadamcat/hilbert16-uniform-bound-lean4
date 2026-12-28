import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Levels of the rates, the reference logarithms and their gaps

Levels of the rates, the reference logarithms and their gaps are common thresholds of every family, and readiness for
them gives the levels. Source: `04-calculus.tex:46–77,795–849`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Levels of the rates, the reference logarithms and their gaps. -/
def levelThreshold (x y w : ℝ) : RateThreshold m :=
  ⟨(List.finRange m).map (fun j => ((RateExpression.speed j : RateExpression m), x)) ++
    ((List.finRange m).map (fun j => ((RateExpression.logarithm j : RateExpression m), y)) ++
      ((List.finRange m).flatMap fun i => (List.finRange m).filterMap fun j =>
        if i < j then some (RateExpression.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), w)
        else none))⟩

theorem commonFar_levelThreshold {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (x y w : ℝ) : CommonFar A (levelThreshold x y w) := by
  intro e he
  simp only [levelThreshold, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and] at he
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inl ⟨j, rfl⟩
  · split_ifs at hij with lt
    · cases hij
      exact Or.inr (Or.inr (Or.inl ⟨i, j, lt, rfl⟩))

theorem levelThreshold_ready {x y w : ℝ} {P : FreePath F} {u : ℝ} (h : (levelThreshold (m := m) x y w).Ready P u) :
    (∀ j, x ≤ P.rate j u) ∧ (∀ j, y ≤ P.referenceLog j u) ∧
      ∀ i j : Fin m, i < j → w ≤ P.referenceLog i u - P.referenceLog j u := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
  · have := h ((RateExpression.speed j : RateExpression m), x) (by simp [levelThreshold])
    simpa [RateExpression.eval] using this
  · have := h ((RateExpression.logarithm j : RateExpression m), y) (by simp [levelThreshold])
    simpa [RateExpression.eval] using this
  · have mem : (RateExpression.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), w) ∈
        (levelThreshold (m := m) x y w).comparisons := by
      simp only [levelThreshold, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
        List.mem_finRange, true_and]
      exact Or.inr (Or.inr ⟨i, j, by rw [if_pos hij]⟩)
    have := h _ mem
    simp only [RateExpression.eval] at this
    linarith

/-- The absolute parameter is large at the far columns of a family.
Source: `02-flags.tex:288–295`; `04-calculus.tex:59–77`. -/
theorem exists_commonFar_clock {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (floor : ℝ) :
    ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i u, (A.test i).workingAnchor - R.backstep < u → far.Ready (A.test i).path u → floor ≤ u := by
  let entry (j : Fin m) : RateExpression m × ℝ := (.logarithm j, Real.exp floor)
  refine ⟨⟨(List.finRange m).map entry⟩, ?_, ?_⟩
  · intro test member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    exact Or.inl ⟨j, rfl⟩
  · intro i u next ready
    let T := A.test i
    have bound : Real.exp floor ≤ T.path.referenceLog T.path.smallestNode u :=
      ready (entry T.path.smallestNode) (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
    rw [T.path.smallest_log u (T.path_backstep.trans_lt next)] at bound
    exact Real.exp_le_exp.mp bound

end Hilbert16.CleanRoom
