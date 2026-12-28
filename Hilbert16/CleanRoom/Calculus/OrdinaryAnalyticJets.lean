import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentAdmission
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The jets of an analytic function of the ordinary coordinates on prepared rooms

The iterated real derivatives of the function are bounded on the closed ball of twice its radius, which lies in its
domain (`OrdinaryAnalytic.Datum.derivBound`). The raw functions are the function of the ordinary part or zero, and
the ordinary part is a projection of norm at most one, so on the rooms of a test of a prepared request every raw jet
of a word is bounded by the bound of the derivatives of the length of the word
(`OrdinaryAnalytic.Datum.evaluation_raw_jet_le`).
Source: `04-calculus.tex:90–109,197–209,210–285,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A unit coordinate direction, real or imaginary, has norm one. -/
theorem norm_unitSlotDirection' {d : ℕ} (j : Fin d) (b : Bool) :
    ‖(Pi.single j (if b then Complex.I else 1) : ComplexSpace d)‖ = 1 := by
  rw [Pi.norm_single]
  cases b <;> simp

/-- On an open set where the function is smooth, the independent jet along a word is the iterated real derivative of
the function at the unit directions of the word. -/
theorem complexIndependentJet_eq_iteratedFDeriv_apply' {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (word : List (ComplexDerivativeSlot d)) :
    ∀ {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet word f x =
        iteratedFDeriv ℝ word.length f x
          (fun i => (Pi.single (word.get i).1 (if (word.get i).2 then Complex.I else 1) :
            ComplexSpace d)) := by
  induction word with
  | nil =>
    intro x _
    change f x = iteratedFDeriv ℝ 0 f x _
    rw [iteratedFDeriv_zero_apply]
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro x hx
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ rest.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top _)
    have hev : Filter.EventuallyEq (nhds x)
        (fun y => iteratedFDeriv ℝ rest.length f y
          (fun i => (Pi.single (rest.get i).1 (if (rest.get i).2 then Complex.I else 1) :
            ComplexSpace d)))
        (complexIndependentJet rest f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (ih hy).symm
    show fderiv ℝ (complexIndependentJet rest f) x (Pi.single j (if b then Complex.I else 1)) =
      iteratedFDeriv ℝ (rest.length + 1) f x _
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' hdiff, ← hev.fderiv_eq (𝕜 := ℝ)]
    rfl

/-- The independent jet of a smooth function is bounded by its iterated real derivative. -/
theorem complexIndependentJet_norm_le_iteratedFDeriv' {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet word f x‖ ≤ ‖iteratedFDeriv ℝ word.length f x‖ := by
  rw [complexIndependentJet_eq_iteratedFDeriv_apply' hU hf word hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  simp only [norm_unitSlotDirection', Finset.prod_const_one, mul_one]

/-- Independent jets of the zero function vanish. -/
theorem complexIndependentJet_zero_fun' {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    rw [complexIndependentJet, ih]
    simp

/-- The ordinary part, as a real linear map. -/
def realPart (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n := (ordinaryMap n k).restrictScalars ℝ

theorem realPart_norm_le : ‖realPart n k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (Fin.castAdd k i)

namespace Datum

variable (L : Datum n b)

theorem value_smooth : ContDiffOn ℝ (⊤ : ℕ∞) L.value L.domain :=
  L.analytic.contDiffOn_of_completeSpace.restrict_scalars ℝ

/-- The iterated derivatives of each order are bounded on the closed ball of twice the radius. -/
theorem exists_derivBound (p : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ w ∈ closedBall (fun i => (b i : ℂ)) (2 * L.radius), ‖iteratedFDeriv ℝ p L.value w‖ ≤ M := by
  have cont : ContinuousOn (iteratedFDerivWithin ℝ p L.value L.domain) L.domain :=
    L.value_smooth.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) L.domain_open.uniqueDiffOn
  have cont' : ContinuousOn (iteratedFDeriv ℝ p L.value) (closedBall (fun i => (b i : ℂ)) (2 * L.radius)) :=
    (cont.congr fun _ hx => (iteratedFDerivWithin_of_isOpen p L.domain_open hx).symm).mono L.ball
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn cont'
  exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩

/-- A bound of the iterated derivatives of one order on the closed ball. -/
def derivBound (p : ℕ) : ℝ := (L.exists_derivBound p).choose

theorem derivBound_nonneg (p : ℕ) : 0 ≤ L.derivBound p := (L.exists_derivBound p).choose_spec.1

theorem norm_iteratedFDeriv_le (p : ℕ) {w : ComplexSpace n}
    (hw : w ∈ closedBall (fun i => (b i : ℂ)) (2 * L.radius)) : ‖iteratedFDeriv ℝ p L.value w‖ ≤ L.derivBound p :=
  (L.exists_derivBound p).choose_spec.2 w hw

/-- A bound of the iterated derivatives of all orders up to a given one. -/
def jetBound (N : ℕ) : ℝ := ∑ p ∈ Finset.range (N + 1), L.derivBound p

theorem jetBound_nonneg (N : ℕ) : 0 ≤ L.jetBound N :=
  Finset.sum_nonneg fun p _ => L.derivBound_nonneg p

theorem derivBound_le_jetBound {p N : ℕ} (h : p ≤ N) : L.derivBound p ≤ L.jetBound N :=
  Finset.single_le_sum (f := L.derivBound) (fun q _ => L.derivBound_nonneg q)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- The jets of the raw functions at a point of the cut whose ordinary part lies in the closed ball. -/
theorem leafValue_jet_le (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ L.cut k) (hball : ordinaryMap n k x ∈ closedBall (fun i => (b i : ℂ)) (2 * L.radius)) :
    ‖complexIndependentJet word (L.leafValue k α) x‖ ≤ L.derivBound word.length := by
  by_cases hα : α.2 = 0
  · have same : L.leafValue k α = L.value ∘ realPart n k := by
      funext y
      simp only [leafValue, hα, ↓reduceIte, Function.comp_apply]
      rfl
    have smooth : ContDiffOn ℝ (⊤ : ℕ∞) (L.value ∘ realPart n k) (L.cut k) := by
      rw [← same]
      exact L.leafValue_smooth k α
    have cutEq : L.cut k = realPart n k ⁻¹' L.domain := rfl
    rw [same]
    refine (complexIndependentJet_norm_le_iteratedFDeriv' (L.cut_open k) smooth hx word).trans ?_
    have within := (realPart n k).iteratedFDerivWithin_comp_right L.value_smooth L.domain_open.uniqueDiffOn
      (cutEq ▸ (L.cut_open k).uniqueDiffOn) (x := x) hx (i := word.length) (WithTop.coe_le_coe.mpr le_top)
    rw [← cutEq, iteratedFDerivWithin_of_isOpen word.length (L.cut_open k) hx,
      iteratedFDerivWithin_of_isOpen word.length L.domain_open (show realPart n k x ∈ L.domain from hx)] at within
    rw [within]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have prod : ∏ _i : Fin word.length, ‖realPart n k‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) realPart_norm_le
    calc ‖iteratedFDeriv ℝ word.length L.value (realPart n k x)‖ * ∏ _i : Fin word.length, ‖realPart n k‖
        ≤ ‖iteratedFDeriv ℝ word.length L.value (realPart n k x)‖ * 1 :=
          mul_le_mul_of_nonneg_left prod (norm_nonneg _)
      _ ≤ L.derivBound word.length := by
          rw [mul_one]
          exact L.norm_iteratedFDeriv_le word.length hball
  · have same : L.leafValue k α = 0 := by
      funext y
      simp only [leafValue, hα, ↓reduceIte, Pi.zero_apply]
    rw [same, complexIndependentJet_zero_fun', Pi.zero_apply, norm_zero]
    exact L.derivBound_nonneg _

variable (K : PacketCore Tag F n b) (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- On the rooms of a test of a request whose larger room lies in the closed ball, the raw jets of the evaluation are
bounded by the bound of the derivatives of the length of the word. -/
theorem evaluation_raw_jet_le {R O : PacketRequest m n k b} (h : R.Refines O) (hroom : O.ordinary.larger ⊆ L.domain)
    (hball : O.ordinary.larger ⊆ closedBall (fun i => (b i : ℂ)) (2 * L.radius)) {T : PacketTest F n b O}
    (E : PacketEvaluation K T) (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    {sign' : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign' j).domain) :
    ‖((L.evaluation K inside h hroom E).raw sign α).jet word z‖ ≤ L.derivBound word.length := by
  change ‖complexIndependentJet word (L.leafValue k α) (T.input z)‖ ≤ _
  refine L.leafValue_jet_le α word (L.input_mem_cut hroom T (mem_rooms hz)) ?_
  rw [ordinaryMap_input]
  exact hball (T.room_ordinary_range hz).2

/-- The larger room of a request refined by a prepared request lies in the closed ball. -/
theorem prepare_larger_ball {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O) :
    O.ordinary.larger ⊆ closedBall (fun i => (b i : ℂ)) (2 * L.radius) :=
  fun _ hz => ball_subset_closedBall ((refines_ordinary' hPO).2 hz).2

end Datum

#print axioms Datum.leafValue_jet_le
#print axioms Datum.evaluation_raw_jet_le

end Hilbert16.CleanRoom.OrdinaryAnalytic
