import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealVectorIndependentJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointwiseTimeJets
import Hilbert16.CleanRoom.Calculus.RealTimeMixedWeights
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.RealJets
/-! # Sampled time derivatives of the real comparison branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped ContDiff Topology

variable {p q : ℕ} {P : RealRegularImplicitProblem p q}

private theorem contDiffAt_on_open {g : ℝ → Space p} {v : ℝ} {a : ℕ} (h : ContDiffAt ℝ a g v) :
    ∃ U : Set ℝ, IsOpen U ∧ v ∈ U ∧ ContDiffOn ℝ a g U := by
  have onUniv : ContDiffWithinAt ℝ a g Set.univ v := h.contDiffWithinAt
  obtain ⟨U, openU, mem, diff⟩ := onUniv.contDiffOn' (m := a) le_rfl (by simp)
  exact ⟨U, openU, mem, by simpa only [insert_eq_of_mem (mem_univ v), univ_inter] using diff⟩

private theorem realTimeEquation_smoothAt (B : RealOrdinaryBranch P) {d : ℕ} {path : ℝ → Space p}
    {u : ℝ} (smooth : ContDiffAt ℝ d path u) (admitted : path u ∈ P.sourceDomain) :
    ContDiffAt ℝ d (realImplicitPathEquation P path) (realTimeUnknownPoint u (B.value (path u))) := by
  let z := realTimeUnknownPoint u (B.value (path u))
  have position : realTimeIndependentInput path z = Fin.append (path u) (B.value (path u)) := by
    simp only [realTimeIndependentInput, z, realTimeUnknownPoint, append_time_zero, append_time_tail]
  have room : realTimeIndependentInput path z ∈ P.ambient := position.symm ▸ branch_mem_ambient P B admitted
  have input : ContDiffAt ℝ d (realTimeIndependentInput path) z := realTimeIndependentInput_smoothAt (by
    simpa only [z, realTimeUnknownPoint, append_time_zero] using smooth)
  exact ((equation_contDiffOn P d).contDiffAt (P.ambient_open.mem_nhds room)).comp z input

private theorem realTimeFrame_eq {path : ℝ → Space p} {z : Space (1 + q)}
    {d : ℕ} (smooth : ContDiffAt ℝ d (realImplicitPathEquation P path) z)
    {j : ℕ} (hj : j ≤ d) (word : Fin j → Fin (1 + q)) :
    realVectorIndependentJet (List.ofFn word) (realImplicitPathEquation P path) z =
      iteratedFDeriv ℝ j (realImplicitPathEquation P path) z
        (fun i => (realFrame (1 + q)).vec (word i)) := by
  have onUniv : ContDiffWithinAt ℝ d (realImplicitPathEquation P path) Set.univ z :=
    smooth.contDiffWithinAt
  obtain ⟨O, openO, mem, diff⟩ := onUniv.contDiffOn' (m := d) le_rfl (by simp)
  have field : ContDiffOn ℝ d (realImplicitPathEquation P path) O := by
    simpa only [insert_eq_of_mem (mem_univ z), univ_inter] using diff
  exact realVectorIndependentJet_ofFn openO field word hj mem

/-- At the selected sample, small mixed equation words containing time bound
the positive real solution jets. The constant precedes the path and sample.
Source: `04-calculus.tex:683–687,825–855,943–967`. -/
theorem realTimeComparison_sampled_jet_le (B : RealOrdinaryBranch P) (d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (path : ℝ → Space p) (u : ℝ),
      ContDiffAt ℝ (d + 1) path u → path u ∈ P.sourceDomain →
      (∀ word : List (Fin (1 + q)), 1 ≤ word.length → word.length ≤ d →
        ‖realVectorIndependentJet word (realImplicitPathEquation P path)
          (realTimeUnknownPoint u (B.value (path u)))‖ ≤ M) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ word : List (Fin (1 + q)), 0 ∈ word → word.length ≤ d →
        ‖realVectorIndependentJet word (realImplicitPathEquation P path)
          (realTimeUnknownPoint u (B.value (path u)))‖ ≤ δ) →
      ∀ a, 0 < a → a ≤ d → ∀ i : Fin q,
        ‖realJet a (fun t => (B.value (path t) i : ℂ)) u‖ ≤ C * δ := by
  classical
  let Q : ℝ := ((1 + q : ℕ) : ℝ) ^ d
  let K := 2 * ‖P.linearization.symm.toContinuousLinearMap‖
  let M' := Q * M + 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM' : 0 ≤ M' := add_nonneg (mul_nonneg hQ hM) zero_le_one
  have cardinal : (1 : ℝ) ≤ ((1 + q : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 q
  refine ⟨markSeq M' K 1 1 1 d * Q, mul_nonneg (markSeq_nonneg _ _ _ _ _ _) hQ, ?_⟩
  intro path u smooth admitted bounds δ nonnegative sampled a low hi i
  let z (t : ℝ) := realTimeUnknownPoint t (B.value (path t))
  let D (t : ℝ) (j : ℕ) := iteratedFDeriv ℝ j (realImplicitPathEquation P path) (z t)
  have eqSmooth : ContDiffAt ℝ (d + 1 : ℕ) (realImplicitPathEquation P path) (z u) :=
    realTimeEquation_smoothAt B smooth admitted
  have center (j : ℕ) (hj : 1 ≤ j) (ord : j ≤ d) : ‖D u j‖ ≤ Q * M := by
    have estimate := (realFrame (1 + q)).norm_le (D u j) hM (fun word => by
      change ‖iteratedFDeriv ℝ j (realImplicitPathEquation P path) (z u)
        (fun l => (realFrame (1 + q)).vec (word l))‖ ≤ M
      rw [← realTimeFrame_eq eqSmooth (ord.trans (Nat.le_succ d)) word]
      exact bounds (List.ofFn word) (by simpa using hj) (by simpa using ord))
    refine estimate.trans ?_
    simp only [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ cardinal ord) hM
  have branch : ContinuousAt (B.value ∘ path) u := (B.analytic _ admitted).continuousAt.comp smooth.continuousAt
  have time : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) := continuous_pi fun _ => continuous_id
  have centerContinuous : ContinuousAt z u := by
    have form : z = (appendL ℝ ℝ 1 q) ∘ fun t => ((fun _ : Fin 1 => t), B.value (path t)) :=
      funext fun t => (appendL_apply ℝ ℝ 1 q ((fun _ => t), B.value (path t))).symm
    rw [form]
    exact (appendL ℝ ℝ 1 q).continuous.continuousAt.comp (time.continuousAt.prodMk branch)
  have near (j : Fin (d + 1)) : ∀ᶠ t in 𝓝 u, 1 ≤ j.val → ‖D t j.val‖ ≤ M' := by
    by_cases hj : 1 ≤ j.val
    · have upto : j.val ≤ d := Nat.le_of_lt_succ j.isLt
      have cont : ContinuousAt (fun t => ‖D t j.val‖) u :=
        ((eqSmooth.continuousAt_iteratedFDeriv (by exact_mod_cast upto.trans (Nat.le_succ d))).comp
          centerContinuous).norm
      have strict : ‖D u j.val‖ < M' :=
        (center j.val hj upto).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      exact (cont.eventually (Iio_mem_nhds strict)).mono (fun _ ht _ => le_of_lt ht)
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  have sourceNear : ∀ᶠ t in 𝓝 u, path t ∈ P.sourceDomain :=
    smooth.continuousAt.eventually (P.source_open.mem_nhds admitted)
  obtain ⟨V, nearV, openV, hitV⟩ := eventually_nhds_iff.mp (sourceNear.and (eventually_all.mpr near))
  obtain ⟨O, openO, hitO, smoothO⟩ := contDiffAt_on_open smooth
  let U := O ∩ V
  have openU : IsOpen U := openO.inter openV
  have hitU : u ∈ U := ⟨hitO, hitV⟩
  have smoothU : ContDiffOn ℝ (d + 1) path U := smoothO.mono inter_subset_left
  have inU : MapsTo path U P.sourceDomain := fun t ht => (nearV t ht.2).1
  have field (t : ℝ) (ht : t ∈ U) (j : ℕ) (hj : 1 ≤ j) (ord : j ≤ d) :
      ‖D t j‖ ≤ M' := (nearV t ht.2).2 ⟨j, Nat.lt_succ_of_le ord⟩ hj
  let σ : ℝ → ℝ := fun t => if t = u then Q * δ else M'
  have hσ (t : ℝ) (_ : t ∈ U) : 0 ≤ σ t := by
    dsimp [σ]
    split
    · exact mul_nonneg hQ nonnegative
    · exact hM'
  have marked (t : ℝ) (ht : t ∈ U) (j : ℕ) (hj : 1 ≤ j) (ord : j ≤ d)
      (w : Fin j → Space (1 + q)) (e : Fin j) (time : ∀ l, l ≠ 0 → w e l = 0) :
      ‖D t j w‖ ≤ 1 * σ t * ∏ l, ‖w l‖ := by
    by_cases same : t = u
    · subst t
      have estimate := (realFrame (1 + q)).norm_apply_le_marked (D u j) {0} nonnegative
        (fun word hit => by
          change ‖iteratedFDeriv ℝ j (realImplicitPathEquation P path) (z u)
            (fun l => (realFrame (1 + q)).vec (word l))‖ ≤ δ
          rw [← realTimeFrame_eq eqSmooth (ord.trans (Nat.le_succ d)) word]
          exact sampled _ (List.mem_ofFn.mpr (by simpa only [Set.mem_singleton_iff] using hit))
            (by simpa using ord))
        w e (fun l hl => time l hl)
      refine estimate.trans ?_
      simp only [σ, if_pos rfl, one_mul, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ cardinal ord) nonnegative) (by positivity)
    · simp only [σ, if_neg same, one_mul]
      exact ((D t j).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (field t ht j hj ord) (by positivity))
  have paid := realBranch_timeJet_le B openU smoothU inU hM' zero_le_one
    σ hσ field marked (Nat.succ_le_of_lt low) hi hitU i
  simpa only [σ, if_pos rfl, mul_assoc] using paid

#print axioms realTimeComparison_sampled_jet_le

end Hilbert16.CleanRoom
