import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.RealJets
/-! # The derivatives of the real branch over a far region

The ordinary derivatives of the real branch of a square are bounded at all far points, and its derivatives
in a free direction are smaller than every power of the earliest free scale in them.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The derivatives of a function of ordinary and free inputs at a far point.
Source: `04-calculus.tex:540–605`. -/
structure FarJets {q : ℕ} (g : Space (n + k) → Space q) (d : ℕ) (K weight ε : ℝ) (x : Space (n + k)) (p : Space k) :
    Prop where
  ordinary : ∀ a, 1 ≤ a → a ≤ d → ∀ word : Fin a → Fin (n + k), (∀ j, word j ∉ range (Fin.natAdd n : Fin k → Fin (n + k))) →
    ‖iteratedFDeriv ℝ a g x (fun j => (realFrame (n + k)).vec (word j))‖ ≤ K
  free : ∀ a, 1 ≤ a → a ≤ d → ∀ (word : Fin a → Fin (n + k)) (l : Fin k), (∃ j, word j = Fin.natAdd n l) →
    (∀ s j, word j = Fin.natAdd n s → l ≤ s) →
    Real.exp (weight * Real.log (p l)) *
      ‖iteratedFDeriv ℝ a g x (fun j => (realFrame (n + k)).vec (word j))‖ ≤ ε

private theorem frame_norm {d : ℕ} (i : Fin d) : ‖(realFrame d).vec i‖ ≤ 1 := by
  change ‖(Pi.single i (1 : ℝ) : Space d)‖ ≤ 1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, norm_one]
  · rw [Pi.single_eq_of_ne h, norm_zero]
    exact zero_le_one

/-- The real branch over an ordinary neighbourhood and a far region has the derivatives of a packet, as soon as the
square is read at the points of its graph there. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem branchFarJets_on (S : CoreSquare P) {A : FlagSequence F} (sat : Saturated A) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) {d : ℕ} {N : Set (Space (n + q))} {M : ℝ} (positive : 0 < M)
    (read : ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v))
    {V : Set (Space n)} (openV : IsOpen V) {T₁ : ℝ} (nonneg : 0 ≤ T₁)
    (near : ∀ y ∈ productSet V (farFree F T₁), Fin.append (fun j => y (Fin.castAdd k j)) (B.value y) ∈ N)
    (source : productSet V (farFree F T₁) ⊆ room.problem.sourceDomain) :
    ∃ K : ℝ, 0 < K ∧ ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, T₁ ≤ T ∧ ∀ c ∈ V, ∀ p ∈ farFree F T,
      FarJets B.value d K weight ε (Fin.append c p) p := by
  classical
  let κ := 2 * ‖room.problem.linearization.symm.toContinuousLinearMap‖
  have κ0 : 0 ≤ κ := by positivity
  let size : ℝ := (Fintype.card (Fin ((n + k) + q)) : ℝ)
  have size0 : 0 ≤ size := Nat.cast_nonneg _
  let M' := (size + 1) ^ d * (M + 1)
  have M'0 : 0 ≤ M' := by positivity
  let Q := (size + 1) ^ d
  have Q0 : 0 ≤ Q := by positivity
  let K := boundSeq M' κ 1 1 d + 1
  have K0 : 0 < K := by have := boundSeq_nonneg M' κ 1 1 d; dsimp only [K]; linarith
  let μ := markSeq M' κ 1 1 Q d
  have μ0 : 0 ≤ μ := markSeq_nonneg M' κ 1 1 Q d
  have powers {j : ℕ} (hj : j ≤ d) : size ^ j ≤ (size + 1) ^ d :=
    (pow_le_pow_left₀ size0 (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  refine ⟨K, K0, fun weight ε hε => ?_⟩
  let W := max weight 0 + 1
  obtain ⟨T₂, nonneg₂, small⟩ := read W 1 one_pos
  obtain ⟨T₃, order⟩ := eventually_atTop.mp (farFree_ordered (F := F) sat 0)
  let T := max (max T₁ T₂) (max T₃ (μ / ε))
  have le₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have le₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have le₃ : T₃ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have le₄ : μ / ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T, le₁, fun c hc p hp => ?_⟩
  have ordered {l r : Fin k} (h : l ≤ r) {y : Space k} (hy : y ∈ farFree F T) : Real.log (y r) ≤ Real.log (y l) := by
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · have := order T le₃ y hy l r lt
      linarith
  -- the branch as an implicit graph over the far region
  have openU : IsOpen (productSet V (farFree F T) : Set (Space (n + k))) := productSet_open _ _ openV (isOpen_farFree F T)
  have into : (productSet V (farFree F T) : Set (Space (n + k))) ⊆ room.problem.sourceDomain :=
    fun x hx => source ⟨hx.1, farFree_mono F nonneg le₁ hx.2⟩
  let G : ImplicitGraph (Space (n + k)) (Space q) (Space ((n + k) + q)) := { independentGraph room.problem B d with
    U := productSet V (farFree F T)
    U_open := openU
    v_smooth := (independentGraph room.problem B d).v_smooth.mono into
    maps := fun y hy => (independentGraph room.problem B d).maps y (into hy)
    zero := fun y hy => (independentGraph room.problem B d).zero y (into hy)
    jacobian_eq := fun y hy => (independentGraph room.problem B d).jacobian_eq y (into hy) }
  have point (y : Space (n + k)) : G.point y = Fin.append y (B.value y) := point_eq_append _ _
  have good (y : Space (n + k)) (hy : y ∈ G.U) :
      SquareRealRead S d M W 1 (Fin.append y (B.value y)) (fun l => Real.log (y (Fin.natAdd n l)))
        (Blueprint.complexify (Fin.append (fun j => y (Fin.castAdd k j)) (B.value y))) := by
    refine small _ (near y ⟨hy.1, farFree_mono F nonneg le₁ hy.2⟩) _ (farFree_mono F nonneg₂ le₂ hy.2) _ ?_
    rw [squareRealProjection_append]
    funext j
    refine Fin.addCases (Fin.addCases (fun l => ?_) (fun l => ?_)) (fun l => ?_) j <;>
      simp only [realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, Fin.append_left, Fin.append_right]
  have earliest {a : ℕ} (word : Fin a → Fin ((n + k) + q)) (h : ∃ s j, word j = timePacketFreeSlots n k q s) :
      ∃ l, (∃ j, word j = timePacketFreeSlots n k q l) ∧ ∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s := by
    have found : ({l | ∃ j, word j = timePacketFreeSlots n k q l} : Set (Fin k)).Nonempty := h
    obtain ⟨l, hl, least⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k)) _ found
    exact ⟨l, hl, fun s j hs => not_lt.mp (least s ⟨j, hs⟩)⟩
  have W0 : 0 ≤ W := by dsimp only [W]; positivity
  have logs {y : Space (n + k)} (hy : y ∈ G.U) (l : Fin k) : 0 ≤ Real.log (y (Fin.natAdd n l)) :=
    (nonneg.trans le₁).trans (hy.2.2.1 l).le
  have words {y : Space (n + k)} (hy : y ∈ G.U) {j : ℕ} (hj : j ≤ d) (word : Fin j → Fin ((n + k) + q)) :
      ‖iteratedFDeriv ℝ j G.F (G.point y) (fun i => (realFrame ((n + k) + q)).vec (word i))‖ ≤ M + 1 := by
    rw [point]
    change ‖iteratedFDeriv ℝ j room.problem.equation _ _‖ ≤ _
    rw [room.actual_equation]
    by_cases h : ∃ s i, word i = timePacketFreeSlots n k q s
    · obtain ⟨l, uses, first⟩ := earliest word h
      have bound := (good y hy).free j hj word l uses first
      have big : 1 ≤ Real.exp (W * Real.log (y (Fin.natAdd n l))) := Real.one_le_exp (mul_nonneg W0 (logs hy l))
      refine (le_mul_of_one_le_left (norm_nonneg _) big).trans (bound.trans ?_)
      linarith
    · push Not at h
      refine ((good y hy).ordinary j hj word fun i => ?_).trans (by linarith)
      rintro ⟨s, hs⟩
      exact h s i hs.symm
  have field (y : Space (n + k)) (hy : y ∈ G.U) (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ G.order) :
      ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M' := by
    refine ((realFrame ((n + k) + q)).norm_le _ (by linarith) (words hy hj)).trans ?_
    exact mul_le_mul_of_nonneg_right (powers hj) (by linarith)
  have inverse (y : Space (n + k)) (hy : y ∈ G.U) : ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ κ :=
    B.inverse_bound y (into hy)
  have member : (Fin.append c p : Space (n + k)) ∈ G.U := append_mem_productSet.mpr ⟨hc, hp⟩
  have unit {a : ℕ} (word : Fin a → Fin (n + k)) : ∏ j, ‖(realFrame (n + k)).vec (word j)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => frame_norm _
  refine ⟨fun a one le word _ => ?_, fun a one le word l uses _ => ?_⟩
  · have h := G.bounded M'0 κ0 norm_srcIncl_le norm_unkIncl_le inverse field a one le _ member
    refine ((iteratedFDeriv ℝ a B.value (Fin.append c p)).le_opNorm _).trans ?_
    calc ‖iteratedFDeriv ℝ a B.value (Fin.append c p)‖ * ∏ j, ‖(realFrame (n + k)).vec (word j)‖
        ≤ boundSeq M' κ 1 1 a * 1 :=
          mul_le_mul h (unit word) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (boundSeq_nonneg _ _ _ _ _)
      _ ≤ K := by
          have := boundSeq_mono M' κ 1 1 le
          dsimp only [K]
          linarith
  · -- the marked directions are the free ones up to `l`
    let marks : Set (Fin ((n + k) + q)) := {i | ∃ s ≤ l, i = timePacketFreeSlots n k q s}
    let σ : Space (n + k) → ℝ := fun y => Real.exp (-(W * Real.log (y (Fin.natAdd n l))))
    have marked (y : Space (n + k)) (hy : y ∈ G.U) (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ G.order)
        (w : Fin j → Space ((n + k) + q)) (i₀ : Fin j)
        (hw : w i₀ ∈ {w : Space ((n + k) + q) | ∀ i ∉ marks, w i = 0}) :
        ‖iteratedFDeriv ℝ j G.F (G.point y) w‖ ≤ Q * σ y * ∏ i, ‖w i‖ := by
      have sigma : 0 ≤ σ y := (Real.exp_pos _).le
      have each (t : Fin j → Fin ((n + k) + q)) (ht : ∃ i, t i ∈ marks) :
          ‖iteratedFDeriv ℝ j G.F (G.point y) (fun i => (realFrame ((n + k) + q)).vec (t i))‖ ≤ σ y := by
        obtain ⟨i, s, sl, hs⟩ := ht
        obtain ⟨l', uses', first⟩ := earliest t ⟨s, i, hs⟩
        have bound := (good y hy).free j hj t l' uses' first
        rw [point]
        change ‖iteratedFDeriv ℝ j room.problem.equation _ _‖ ≤ _
        rw [room.actual_equation]
        have grow : W * Real.log (y (Fin.natAdd n l)) ≤ W * Real.log (y (Fin.natAdd n l')) :=
          mul_le_mul_of_nonneg_left (ordered ((first s i hs).trans sl) hy.2) W0
        dsimp only [σ]
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr grow) (norm_nonneg _)).trans bound
      have h := (realFrame ((n + k) + q)).norm_apply_le_marked (iteratedFDeriv ℝ j G.F (G.point y)) marks sigma each w i₀ hw
      refine h.trans ?_
      have := powers hj
      gcongr
    have result := G.marked M'0 κ0 norm_srcIncl_le norm_unkIncl_le Q0 inverse field
      {e : Space (n + k) | ∃ s ≤ l, e = (realFrame (n + k)).vec (Fin.natAdd n s)}
      {w : Space ((n + k) + q) | ∀ i ∉ marks, w i = 0} (by
        rintro _ ⟨s, sl, rfl⟩ i hi
        change (Fin.append (Pi.single (Fin.natAdd n s) (1 : ℝ) : Space (n + k)) (0 : Space q)) i = 0
        refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i hi
        · rw [Fin.append_left]
          refine Pi.single_eq_of_ne (fun same => hj ⟨s, sl, ?_⟩) _
          rw [same]
          rfl
        · rw [Fin.append_right]
          rfl) σ (fun _ _ => (Real.exp_pos _).le) marked a one le _ member
    obtain ⟨j₀, hj₀⟩ := uses
    have h := result (fun j => (realFrame (n + k)).vec (word j)) j₀ ⟨l, le_rfl, by rw [hj₀]⟩
    change ‖iteratedFDeriv ℝ a B.value (Fin.append c p) _‖ ≤ _ at h
    have value : σ (Fin.append c p) = Real.exp (-(W * Real.log (p l))) := by
      dsimp only [σ]
      rw [Fin.append_right]
    have total : ‖iteratedFDeriv ℝ a B.value (Fin.append c p) (fun j => (realFrame (n + k)).vec (word j))‖ ≤
        μ * Real.exp (-(W * Real.log (p l))) := by
      refine h.trans ?_
      rw [value]
      have mono : markSeq M' κ 1 1 Q a ≤ μ := markSeq_mono M' κ 1 1 Q le
      calc markSeq M' κ 1 1 Q a * Real.exp (-(W * Real.log (p l))) * ∏ j, ‖(realFrame (n + k)).vec (word j)‖
          ≤ markSeq M' κ 1 1 Q a * Real.exp (-(W * Real.log (p l))) * 1 :=
            mul_le_mul_of_nonneg_left (unit word) (mul_nonneg (markSeq_nonneg _ _ _ _ _ _) (Real.exp_pos _).le)
        _ ≤ μ * Real.exp (-(W * Real.log (p l))) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right mono (Real.exp_pos _).le
    have log0 : 0 ≤ Real.log (p l) := (nonneg.trans le₁).trans (hp.2.1 l).le
    have low : μ / ε < Real.log (p l) := le₄.trans_lt (hp.2.1 l)
    have paid : μ ≤ ε * Real.exp (Real.log (p l)) := by
      rw [div_lt_iff₀ hε] at low
      have := Real.add_one_le_exp (Real.log (p l))
      nlinarith
    calc Real.exp (weight * Real.log (p l)) *
          ‖iteratedFDeriv ℝ a B.value (Fin.append c p) (fun j => (realFrame (n + k)).vec (word j))‖
        ≤ Real.exp (weight * Real.log (p l)) * (μ * Real.exp (-(W * Real.log (p l)))) :=
          mul_le_mul_of_nonneg_left total (Real.exp_pos _).le
      _ ≤ Real.exp (max weight 0 * Real.log (p l)) * (μ * Real.exp (-(W * Real.log (p l)))) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_nonneg μ0 (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) log0
      _ = μ * Real.exp (-Real.log (p l)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [W]
          ring
      _ ≤ ε := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          exact paid

/-- The real branch over an ordinary neighbourhood and a far region has the derivatives of a packet.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem branchFarJets (S : CoreSquare P) {A : FlagSequence F} (sat : Saturated A) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) {d : ℕ} {N : Set (Space (n + q))} {M : ℝ} (positive : 0 < M)
    (read : ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v))
    {V : Set (Space n)} (openV : IsOpen V)
    (near : ∀ c ∈ V, ∀ x ∈ closedBall u room.problem.radius, Fin.append c x ∈ N) {T₁ : ℝ} (nonneg : 0 ≤ T₁)
    (source : productSet V (farFree F T₁) ⊆ room.problem.sourceDomain) :
    ∃ K : ℝ, 0 < K ∧ ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, T₁ ≤ T ∧ ∀ c ∈ V, ∀ p ∈ farFree F T,
      FarJets B.value d K weight ε (Fin.append c p) p :=
  S.branchFarJets_on sat room B positive read openV nonneg
    (fun y hy => near _ hy.1 _ (room.root_room B (source hy))) source

#print axioms branchFarJets_on
#print axioms branchFarJets

end Hilbert16.CleanRoom.CoreSquare
