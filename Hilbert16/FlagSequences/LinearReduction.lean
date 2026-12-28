import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Directions
/-!
# Linear reduction of finite real sequences

Successive limiting directions give a fixed linear coordinate change with
ordered divergent coordinates and convergent ordinary residuals.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The signature with every node free and zero dependent coefficients. -/
def allFreeSignature (m : ℕ) : FlagSignature m m where
  freeNode := (OrderIso.refl _).toOrderEmbedding
  coefficient := fun _ _ => 0
  triangular := by intros; rfl
  leading := by intro i hi; exact (hi ⟨i, rfl⟩).elim

/-- An ordered positive family and convergent ordinary coordinates define
an all-free ordinary flag on the full coordinate space. -/
def allFreeOrdinary {m n : ℕ} (scale : ℕ → Space m)
    (hpositive : ∀ q i, 0 < scale q i)
    (hdiverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop)
    (hhierarchy : ∀ i j, i < j →
      Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0))
    (ordinary : ℕ → Space n) (ordinaryLimit : Space n)
    (hconverges : Tendsto ordinary atTop (𝓝 ordinaryLimit)) :
    OrdinaryFlag (allFreeSignature m) n where
  sequence := {
    scale := scale
    positive := hpositive
    diverges := hdiverges
    hierarchy := hhierarchy
    background := fun _ => 0
    backgroundLimit := 0
    background_converges := tendsto_const_nhds
    exact_dependency := by intro q i hi; exact (hi ⟨i, rfl⟩).elim }
  ordinary := ordinary
  ordinaryLimit := ordinaryLimit
  ordinary_converges := hconverges
  chart := univ
  chart_open := isOpen_univ
  selected_inside := by intros; trivial
  backgroundValue := fun _ _ => 0
  background_analytic := by intro i; exact analyticOnNhd_const
  background_identity := by intro q i hi; exact (hi ⟨i, rfl⟩).elim

/-- Reindex a finite coordinate space without changing its entries. -/
def spaceCongr {a b : ℕ} (h : a = b) : Space a ≃L[ℝ] Space b :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin b => ℝ) (finCongr h)

@[simp] theorem spaceCongr_apply {a b : ℕ} (h : a = b) (x : Space a) (i : Fin b) :
    spaceCongr h x i = x (Fin.cast h.symm i) := rfl

/-- Lift a coordinate change while fixing a new first coordinate. -/
def prependEquiv {a b : ℕ} (e : Space a ≃L[ℝ] Space b) :
    Space (a + 1) ≃L[ℝ] Space (b + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Fin.cons (x 0) (e (Fin.tail x))
    invFun := fun y => Fin.cons (y 0) (e.symm (Fin.tail y))
    left_inv := by intro x; simp
    right_inv := by intro y; simp
    map_add' := by
      intro x y
      have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
      simp only [ht, map_add]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x
      have ht : Fin.tail (c • x) = c • Fin.tail x := rfl
      simp only [ht, map_smul]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] theorem prependEquiv_apply {a b : ℕ} (e : Space a ≃L[ℝ] Space b)
    (x : Space (a + 1)) : prependEquiv e x = Fin.cons (x 0) (e (Fin.tail x)) := rfl

/-- A nonzero limiting direction determines a leading coordinate and a
complement on which that direction vanishes. -/
def directionEquiv {n : ℕ} (v : Space (n + 1)) (p : Fin (n + 1)) (hp : v p ≠ 0) :
    Space (n + 1) ≃L[ℝ] Space (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Fin.cons (x p / v p)
      (fun i => x (p.succAbove i) - v (p.succAbove i) * (x p / v p))
    invFun := fun y => p.insertNth (v p * y 0)
      (fun i => y i.succ + v (p.succAbove i) * y 0)
    left_inv := by
      intro x
      apply Fin.insertNth_eq_iff.mpr
      constructor
      · simp only [Fin.cons_zero]; field_simp
      · ext i
        simp [Fin.removeNth]
    right_inv := by
      intro y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hp]
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_div] <;> ring
    map_smul' := by
      intro c x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [mul_div_assoc] <;> ring }

@[simp] theorem directionEquiv_apply {n : ℕ} (v : Space (n + 1))
    (p : Fin (n + 1)) (hp : v p ≠ 0) (x : Space (n + 1)) :
    directionEquiv v p hp x = Fin.cons (x p / v p)
      (fun i => x (p.succAbove i) - v (p.succAbove i) * (x p / v p)) := rfl

@[simp] theorem directionEquiv_self {n : ℕ} (v : Space (n + 1))
    (p : Fin (n + 1)) (hp : v p ≠ 0) :
    directionEquiv v p hp v = Fin.cons 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [directionEquiv_apply, hp]

/-- A limiting direction of norm one supplies a positive divergent first
coordinate and a complementary residual negligible relative to it. -/
theorem direction_split {n : ℕ} (x : ℕ → Space (n + 1))
    (v : Space (n + 1)) (p : Fin (n + 1)) (hp : v p ≠ 0)
    (hnorm : Tendsto (fun q => ‖x q‖) atTop atTop)
    (hv : Tendsto (fun q => ‖x q‖⁻¹ • x q) atTop (𝓝 v)) :
    Tendsto (fun q => directionEquiv v p hp (x q) 0) atTop atTop ∧
    Tendsto (fun q => (directionEquiv v p hp (x q) 0)⁻¹ •
      Fin.tail (directionEquiv v p hp (x q))) atTop (𝓝 (0 : Space n)) := by
  let e := directionEquiv v p hp
  have he : Tendsto (fun q => ‖x q‖⁻¹ • e (x q)) atTop (𝓝 (Fin.cons 1 0)) := by
    simpa only [Function.comp_def, map_smul, e, directionEquiv_self] using
      (e.continuous.tendsto v).comp hv
  have hfirst : Tendsto (fun q => ‖x q‖⁻¹ * e (x q) 0) atTop (𝓝 1) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero] using
      (tendsto_pi_nhds.mp he) 0
  constructor
  · apply (hnorm.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hfirst).congr'
    filter_upwards [hnorm.eventually_gt_atTop 0] with q hq
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hq), one_mul]
  · apply tendsto_pi_nhds.mpr
    intro i
    have hi : Tendsto (fun q => ‖x q‖⁻¹ * e (x q) i.succ) atTop (𝓝 0) := by
      simpa only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Pi.zero_apply] using
        (tendsto_pi_nhds.mp he) i.succ
    have hquot : Tendsto (fun q => (‖x q‖⁻¹ * e (x q) i.succ) /
        (‖x q‖⁻¹ * e (x q) 0)) atTop (𝓝 0) := by
      convert hi.div hfirst one_ne_zero using 1 <;> simp
    apply hquot.congr'
    filter_upwards [hnorm.eventually_gt_atTop 0] with q hq
    change (‖x q‖⁻¹ * e (x q) i.succ) / (‖x q‖⁻¹ * e (x q) 0) =
      (e (x q) 0)⁻¹ * e (x q) i.succ
    rw [mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt hq))]
    rw [div_eq_mul_inv, mul_comm]

/-- If the selected inputs converge, all inputs are ordinary coordinates. -/
theorem reduction_of_converges {r : ℕ} (input : ℕ → Space r)
    (v : Space r) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hv : Tendsto (input ∘ φ) atTop (𝓝 v)) : Nonempty (LinearFlagReduction input) := by
  let A : OrdinaryFlag (allFreeSignature 0) r := allFreeOrdinary
    (fun _ => Fin.elim0) (by intro q i; exact i.elim0)
    (by intro i; exact i.elim0) (by intro i; exact i.elim0)
    (input ∘ φ) v hv
  refine ⟨{
    scaleCount := 0
    ordinaryCount := r
    coordinateChange := spaceCongr ((Nat.zero_add r).symm)
    signature := allFreeSignature 0
    all_free := fun i => ⟨i, rfl⟩
    flag := A
    subsequence := φ
    strictMono := hφ
    exact_coordinates := ?_ }⟩
  intro q
  ext i
  simp only [spaceCongr_apply, A, allFreeOrdinary, Fin.elim0_append, Function.comp_def]

/-- A negligible residual decomposition can be placed after its divergent
leading coordinate using one fixed invertible coordinate change. -/
theorem reduction_prepend {r : ℕ} (input : ℕ → Space (r + 1))
    (e : Space (r + 1) ≃L[ℝ] Space (r + 1))
    (D : LinearFlagReduction (fun q => Fin.tail (e (input q))))
    (hdiv : Tendsto (fun q => e (input q) 0) atTop atTop)
    (hsmall : Tendsto (fun q => (e (input q) 0)⁻¹ • Fin.tail (e (input q)))
      atTop (𝓝 (0 : Space r))) : Nonempty (LinearFlagReduction input) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hdiv.comp D.strictMono.tendsto_atTop).eventually_gt_atTop 0)
  have hshift : Tendsto (fun q : ℕ => q + N) atTop atTop := tendsto_add_atTop_nat N
  let scales : ℕ → Space (D.scaleCount + 1) := fun q =>
    Fin.cons (e (input (D.subsequence (q + N))) 0) (D.flag.sequence.scale (q + N))
  have hpositive : ∀ q i, 0 < scales q i := by
    intro q i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hN (q + N) (by omega)
    · exact D.flag.sequence.positive (q + N) j
  have hdiverges : ∀ i, Tendsto (fun q => scales q i) atTop atTop := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hdiv.comp (D.strictMono.tendsto_atTop.comp hshift)
    · exact (D.flag.sequence.diverges j).comp hshift
  have htrans : Tendsto (fun q => D.coordinateChange
      ((e (input (D.subsequence q)) 0)⁻¹ • Fin.tail (e (input (D.subsequence q)))))
      atTop (𝓝 (0 : Space (D.scaleCount + D.ordinaryCount))) := by
    simpa only [map_zero, Function.comp_def] using
      (D.coordinateChange.continuous.tendsto 0).comp
        (hsmall.comp D.strictMono.tendsto_atTop)
  have hratio : ∀ j, Tendsto (fun q => D.flag.sequence.scale q j /
      e (input (D.subsequence q)) 0) atTop (𝓝 0) := by
    intro j
    have h := (tendsto_pi_nhds.mp htrans) (Fin.castAdd D.ordinaryCount j)
    simpa only [map_smul, D.exact_coordinates, Pi.smul_apply, smul_eq_mul,
      Fin.append_left, Pi.zero_apply, div_eq_mul_inv, mul_comm] using h
  have hhierarchy : ∀ i j, i < j →
      Tendsto (fun q => scales q j / scales q i) atTop (𝓝 0) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simpa only [scales, Fin.cons_zero, Fin.cons_succ, Function.comp_def] using
          (hratio j).comp hshift
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa only [scales, Fin.cons_succ, Function.comp_def] using
          (D.flag.sequence.hierarchy i j (Fin.succ_lt_succ_iff.mp hij)).comp hshift
  let A := allFreeOrdinary scales hpositive hdiverges hhierarchy
    (fun q => D.flag.ordinary (q + N)) D.flag.ordinaryLimit
    (D.flag.ordinary_converges.comp hshift)
  refine ⟨{
    scaleCount := D.scaleCount + 1
    ordinaryCount := D.ordinaryCount
    coordinateChange := (e.trans (prependEquiv D.coordinateChange)).trans
      (spaceCongr (Nat.add_right_comm D.scaleCount D.ordinaryCount 1))
    signature := allFreeSignature (D.scaleCount + 1)
    all_free := fun i => ⟨i, rfl⟩
    flag := A
    subsequence := fun q => D.subsequence (q + N)
    strictMono := D.strictMono.comp (fun a b h => Nat.add_lt_add_right h N)
    exact_coordinates := ?_ }⟩
  intro q
  simp only [ContinuousLinearEquiv.trans_apply, prependEquiv_apply,
    D.exact_coordinates, A, allFreeOrdinary, scales, Fin.append_cons]
  rfl

/-- Compose the exact subsequence map of a linear reduction with an earlier
subsequence selection. -/
theorem reduction_subsequence {r : ℕ} (input : ℕ → Space r)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (D : LinearFlagReduction (input ∘ φ)) :
    Nonempty (LinearFlagReduction input) := by
  exact ⟨{
    scaleCount := D.scaleCount
    ordinaryCount := D.ordinaryCount
    coordinateChange := D.coordinateChange
    signature := D.signature
    all_free := D.all_free
    flag := D.flag
    subsequence := φ ∘ D.subsequence
    strictMono := hφ.comp D.strictMono
    exact_coordinates := D.exact_coordinates }⟩

/-- Finite-dimensional elimination terminates by dropping one complementary
dimension at each unbounded limiting direction. -/
theorem linear_reduction {r : ℕ} (input : ℕ → Space r) :
    Nonempty (LinearFlagReduction input) := by
  classical
  induction r with
  | zero =>
    exact reduction_of_converges input 0 id strictMono_id
      (tendsto_pi_nhds.mpr fun i => i.elim0)
  | succ r ih =>
    rcases convergent_or_direction input with hbounded | hescapes
    · obtain ⟨v, φ, hφ, hv⟩ := hbounded
      exact reduction_of_converges input v φ hφ hv
    · obtain ⟨v, φ, hφ, hunit, hnorm, hv⟩ := hescapes
      have hvne : v ≠ 0 := by
        intro h
        simpa [h] using hunit
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hvne
      let e := directionEquiv v p hp
      obtain ⟨hdiv, hsmall⟩ := direction_split (input ∘ φ) v p hp hnorm hv
      obtain ⟨D⟩ := ih (fun q => Fin.tail (e (input (φ q))))
      obtain ⟨E⟩ := reduction_prepend (input ∘ φ) e D hdiv hsmall
      exact reduction_subsequence input φ hφ E

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

/-- Finite linear reduction into ordered divergent scales and convergent
ordinary coordinates. Source: 02-flags.tex:92–118. -/
theorem flag_linear_reduction_proof {r : ℕ} (input : ℕ → Space r) :
    Nonempty (LinearFlagReduction input) :=
  Hilbert16.FlagSequences.linear_reduction input

#print axioms flag_linear_reduction_proof

end Hilbert16.Blueprint.Packages
