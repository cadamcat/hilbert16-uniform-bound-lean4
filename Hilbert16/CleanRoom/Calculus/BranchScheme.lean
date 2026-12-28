import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealBranch
/-! # The recording scheme of a real branch

The real branch of a square over a far region, read in the free logarithms, has a recording scheme of every
order at which each complex input has one recorded root for each mark.
Source: `04-calculus.tex:46–77,540–605,675–687,825–855,889–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

theorem LogJets.weaken {g : Space (n + k) → Space q} {d : ℕ} {K K' weight ε ε' : ℝ} {z : Space (n + k)}
    (h : LogJets g d K weight ε z) (le : K ≤ K') (le' : ε ≤ ε') : LogJets g d K' weight ε' z :=
  ⟨fun a one low word none => (h.ordinary a one low word none).trans le,
    fun a one low word l uses first => (h.free a one low word l uses first).trans le'⟩

/-- A recording scheme for the real branch of one room of a square. Its ordinary room and its level lie in the
source of the branch. Source: `04-calculus.tex:675–687,825–855,889–939`. -/
structure SchemeOf {S : CoreSquare P} (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (X : CentreScheme F n q) : Prop where
  branch : X.branch = fun z => B.value (logInput n k z)
  room_open : IsOpen X.room
  room_contains : b ∈ X.room
  height_positive : 0 < X.height
  height_one : X.height ≤ 1
  source : productSet X.room (farFree F X.level) ⊆ room.problem.sourceDomain
  level_one : 1 ≤ X.level
  unique : RecordsUnique P X

/-- The real branch over a far region has recording schemes of every order.
Source: `04-calculus.tex:46–77,540–605,675–687,825–855,889–939`. -/
theorem exists_branchScheme {S : CoreSquare P} (reads : S.RegionReads) {A : FlagSequence F} (sat : Saturated A)
    (M broad : ℕ) (orders : broad + 2 ≤ M) {power : ℝ} (power0 : 0 ≤ power) (floor : ℝ)
    {near : Set (Space (n + q))} (openNear : IsOpen near) (inNear : Fin.append b u ∈ near) :
    ∃ (room : CoreRoom S) (B : RealOrdinaryBranch room.problem) (X : CentreScheme F n q),
      SchemeOf room B X ∧ X.order = M ∧ X.broad = broad ∧ X.power = power ∧ floor ≤ X.level ∧
      room.problem.linearization = squareRealLinearization P ∧
      (∀ c ∈ X.room, ∀ x ∈ closedBall u room.problem.radius, Fin.append c x ∈ near) ∧
      ∃ K : ℝ, 1 ≤ K ∧ X.Regular K := by
  classical
  obtain ⟨N, M₀, openN, inN, positive, read⟩ := reads (M + 1)
  obtain ⟨room, V, T₁, openV, inV, nonneg, linear, fit, source⟩ :=
    S.exists_regionRoom reads sat (openN.inter openNear) ⟨inN, inNear⟩
  obtain ⟨B⟩ := Packages.real_regular_implicit_branch_proof room.problem
  obtain ⟨K₀, K₀0, far⟩ := S.branchFarJets sat room B (d := M + 1) positive read openV
    (fun c hc x hx => (fit c hc x hx).1) nonneg source
  let C : ℝ := 1 + ∑ a ∈ Finset.range (M + 1 + 1), (Fintype.card (OrderedFinpartition a) : ℝ)
  have C0 : 0 < C := by
    have : (0 : ℝ) ≤ ∑ a ∈ Finset.range (M + 1 + 1), (Fintype.card (OrderedFinpartition a) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [C]
    linarith
  let K := max 1 (C * K₀)
  let weight : ℝ := 3 * (M + 1) * power
  have weight0 : 0 ≤ weight := by positivity
  obtain ⟨T₂, le₂, jets⟩ := far (weight + (M + 1 : ℕ)) (1 / C) (by positivity)
  obtain ⟨T₃, order⟩ := eventually_atTop.mp (farFree_ordered (F := F) sat 0)
  obtain ⟨height, height0, unique⟩ := exists_recordsUnique n k M broad orders power0 (le_max_left 1 (C * K₀))
  obtain ⟨ρ, ρ0, ball_⟩ := Metric.isOpen_iff.mp openV b inV
  let level := max (max 1 floor) (max T₂ T₃)
  have level₁ : 1 ≤ level := (le_max_left _ _).trans (le_max_left _ _)
  have level₂ : T₂ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
  have level₃ : T₃ ≤ level := (le_max_right _ _).trans (le_max_right _ _)
  have T₂0 : 0 ≤ T₂ := nonneg.trans le₂
  let X : CentreScheme F n q := {
    branch := fun z => B.value (logInput n k z)
    room := ball b (min ρ (1 / 2))
    level := level
    order := M
    broad := broad
    power := power
    height := min height 1 }
  have inside : X.room ⊆ V := (ball_subset_ball (min_le_left _ _)).trans ball_
  have sourced : productSet X.room (farFree F X.level) ⊆ room.problem.sourceDomain := fun x hx =>
    source ⟨inside hx.1, farFree_mono F nonneg (le₂.trans level₂) hx.2⟩
  have ordered (p : Space k) (hp : p ∈ farFree F X.level) (l r : Fin k) (h : l ≤ r) :
      Real.log (p r) ≤ Real.log (p l) := by
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · have := order level level₃ p hp l r lt
      linarith
  have regular : X.Regular K := by
    refine ⟨level₁, convex_ball _ _, fun x hx y hy j => ?_, ordered, fun z ordinary hz => ?_⟩
    · have h₁ := (norm_le_pi_norm (x - b) j).trans_lt ((mem_ball_iff_norm.mp hx).trans_le (min_le_right _ _))
      have h₂ := (norm_le_pi_norm (y - b) j).trans_lt ((mem_ball_iff_norm.mp hy).trans_le (min_le_right _ _))
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h₁ h₂
      rw [abs_lt] at h₁ h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have member : logInput n k z ∈ room.problem.sourceDomain := sourced (append_mem_productSet.mpr ⟨ordinary, hz⟩)
      have smooth : ContDiffAt ℝ ∞ B.value (logInput n k z) := (B.analytic _ member).contDiffAt
      refine ⟨smooth.comp z (logInput_smooth n k).contDiffAt, ?_⟩
      have old := jets _ (inside ordinary) _ (farFree_mono F T₂0 level₂ hz)
      have large (l : Fin k) : 0 ≤ z (Fin.natAdd n l) := by
        have h := hz.2.1 l
        simp only [Real.log_exp] at h
        linarith
      obtain ⟨C', _, same, h⟩ := old.logs (z := z) K₀0.le (by positivity) weight0
        (smooth.of_le (by exact_mod_cast le_top)) large
        (fun l r lr => by simpa only [Real.log_exp] using ordered _ hz l r lr)
      subst same
      exact h.weaken (le_max_right _ _) (le_of_eq (mul_one_div_cancel C0.ne'))
  refine ⟨room, B, X, ⟨rfl, isOpen_ball, mem_ball_self (lt_min ρ0 (by norm_num)), lt_min height0 one_pos,
    min_le_right _ _, sourced, level₁, unique P X rfl rfl rfl (min_le_left _ _) regular⟩, rfl, rfl, rfl,
    (le_max_right _ _).trans (le_max_left _ _), linear, fun c hc x hx => (fit c (inside hc) x hx).2,
    _, le_max_left _ _, regular⟩

#print axioms exists_branchScheme

end Hilbert16.CleanRoom
