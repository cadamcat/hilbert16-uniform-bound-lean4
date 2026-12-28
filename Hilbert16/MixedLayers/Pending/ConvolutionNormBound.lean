import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Pending.ConvolutionEntire
/-!
# Young-type bounds for exponential convolutions with nonnegative costs
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators


private theorem exponentialConvolution_cons_cons_eq_time_real (a b : ℂ) (tail : List ℂ) {L : ℝ} (hL : 0 ≤ L) :
    exponentialConvolution (a :: b :: tail) (L : ℂ) =
      ∫ s in (0 : ℝ)..L, Complex.exp (-a * (s : ℂ)) *
        exponentialConvolution (b :: tail) ((L - s : ℝ) : ℂ) := by
  by_cases hL0 : L = 0
  · subst L
    simp [exponentialConvolution]
  · have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := fun s : ℝ => Complex.exp (-a * (s : ℂ)) *
        exponentialConvolution (b :: tail) ((L - s : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := L)
    change (L : ℂ) * _ = _
    let f : ℝ → ℂ := fun s => Complex.exp (-a * (s : ℂ)) *
      exponentialConvolution (b :: tail) ((L - s : ℝ) : ℂ)
    have hfun : ∀ t : ℝ, Complex.exp (-a * ((L : ℂ) * (t : ℂ))) *
        exponentialConvolution (b :: tail) (L * (1 - (t : ℂ))) = f (L * t) := by
      intro t
      dsimp [f]
      congr 2
      · push_cast
        ring
      · congr 1
        push_cast
        ring
    calc
      (L : ℂ) * (∫ t in (0 : ℝ)..1, Complex.exp (-a * ((L : ℂ) * (t : ℂ))) *
          exponentialConvolution (b :: tail) (L * (1 - (t : ℂ))))
          = (L : ℝ) • (∫ t in (0 : ℝ)..1, f (L * t)) := by
            rw [show (L : ℂ) * (∫ t in (0 : ℝ)..1, Complex.exp (-a * ((L : ℂ) * (t : ℂ))) *
              exponentialConvolution (b :: tail) (L * (1 - (t : ℂ)))) =
              (L : ℝ) • (∫ t in (0 : ℝ)..1, Complex.exp (-a * ((L : ℂ) * (t : ℂ))) *
                exponentialConvolution (b :: tail) (L * (1 - (t : ℂ)))) by simp]
            congr 1
            rw [intervalIntegral.integral_congr fun t _ => hfun t]
      _ = ∫ s in L * 0..L * 1, f s := hcomp
      _ = ∫ s in (0 : ℝ)..L, f s := by simp

private theorem integral_exp_neg_mul_le_inv {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ s in (0 : ℝ)..L, Real.exp (-a * s) ≤ a⁻¹ := by
  have hc : -a ≠ 0 := by linarith
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := L) (c := -a)
  have hF : (∫ x in (0 : ℝ)..(-a * L), Real.exp x) = Real.exp (-a * L) - 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (-a * L),
        HasDerivAt Real.exp (Real.exp x) x := fun x _ => Real.hasDerivAt_exp x
    have hint : IntervalIntegrable Real.exp MeasureTheory.volume 0 (-a * L) :=
      Real.continuous_exp.intervalIntegrable 0 (-a * L)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have heq : (-a) * (∫ s in (0 : ℝ)..L, Real.exp (-a * s)) =
      Real.exp (-a * L) - 1 := by
    calc
      (-a) * (∫ s in (0 : ℝ)..L, Real.exp (-a * s)) =
          (-a) • (∫ s in (0 : ℝ)..L, Real.exp (-a * s)) := by simp [smul_eq_mul]
      _ = ∫ x in (-a) * 0..(-a) * L, Real.exp x := hcomp
      _ = ∫ x in (0 : ℝ)..(-a * L), Real.exp x := by rw [mul_zero]
      _ = Real.exp (-a * L) - 1 := hF
  have hexp : 0 ≤ Real.exp (-a * L) := (Real.exp_pos _).le
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [heq]

private theorem prod_erase_eq_succAbove {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase k, f j) = ∏ i : Fin n, f (k.succAbove i) := by
  rw [Fin.univ_succAbove n k]
  simp

private theorem exponential_kernel_integral_factorization (a L : ℝ) (g : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..L, Real.exp (-a * s) * g (L - s)) =
      Real.exp (-a * L) * ∫ w in (0 : ℝ)..L, Real.exp (a * w) * g w := by
  let f : ℝ → ℝ := fun w => Real.exp (-a * (L - w)) * g w
  have hleft : (∫ s in (0 : ℝ)..L, Real.exp (-a * s) * g (L - s)) =
      ∫ s in (0 : ℝ)..L, f (L - s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp [f]
    congr 1
    congr 1
    ring
  have hchange : (∫ s in (0 : ℝ)..L, f (L - s)) = ∫ w in (0 : ℝ)..L, f w := by
    simpa [f] using (intervalIntegral.integral_comp_sub_left
      (f := f) (d := L) (a := (0 : ℝ)) (b := L))
  rw [hleft, hchange]
  have hpoint : ∀ w : ℝ, f w = Real.exp (-a * L) * (Real.exp (a * w) * g w) := by
    intro w
    dsimp [f]
    calc
      Real.exp (-a * (L - w)) * g w = Real.exp ((-a * L) + a * w) * g w := by
        congr 1
        ring
      _ = Real.exp (-a * L) * (Real.exp (a * w) * g w) := by rw [Real.exp_add]; ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]

private theorem exponential_convolution_integral_bound {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (g : ℝ → ℝ) (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x) :
    Continuous (fun u => ∫ s in (0 : ℝ)..u, Real.exp (-a * s) * g (u - s)) ∧
      (∫ u in (0 : ℝ)..L, ∫ s in (0 : ℝ)..u, Real.exp (-a * s) * g (u - s)) ≤
        a⁻¹ * ∫ u in (0 : ℝ)..L, g u := by
  let K : ℝ → ℝ := fun w => Real.exp (a * w) * g w
  let F : ℝ → ℝ := fun x => ∫ w in (0 : ℝ)..x, K w
  let v : ℝ → ℝ := fun x => Real.exp (-a * x) * F x
  have hK : Continuous K := by
    dsimp [K]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id) |>.mul hg
  have hFderiv (x : ℝ) : HasDerivAt F (K x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hK.intervalIntegrable 0 x
    · exact hK.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)
    · exact hK.continuousAt
  have hvderiv (x : ℝ) : HasDerivAt v (g x - a * v x) x := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-a * y))
        (-a * Real.exp (-a * x)) x := by
      convert (Real.hasDerivAt_exp (-a * x)).comp x ((hasDerivAt_id x).const_mul (-a)) using 1
      · funext y
        congr 1
      · ring
    have hmul := hexp.mul (hFderiv x)
    change HasDerivAt (fun y => Real.exp (-a * y) * F y)
        ((-a * Real.exp (-a * x)) * F x + Real.exp (-a * x) * K x) x at hmul
    have hcancel : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
      rw [← Real.exp_add]
      simp
    convert hmul using 1
    simp only [v, K, F]
    have hterm : Real.exp (-a * x) * (Real.exp (a * x) * g x) = g x := by
      rw [← mul_assoc, hcancel]
      simp
    rw [hterm]
    ring
  have hvEq (x : ℝ) : v x = ∫ s in (0 : ℝ)..x, Real.exp (-a * s) * g (x - s) := by
    rw [exponential_kernel_integral_factorization]
  have hv0 : v 0 = 0 := by simp [v, F]
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr (fun x => (hvderiv x).continuousAt)
  have hav : Continuous (fun x : ℝ => a * v x) := continuous_const.mul hvcont
  have hFTC : (∫ x in (0 : ℝ)..L, g x) - a * ∫ x in (0 : ℝ)..L, v x = v L := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := L) (f := v) (f' := fun x => g x - a * v x)
      (fun x _ => hvderiv x)
      ((hg.sub hav).intervalIntegrable 0 L)
    have hgInt : IntervalIntegrable g MeasureTheory.volume 0 L := hg.intervalIntegrable 0 L
    have hvInt : IntervalIntegrable (fun x => a * v x) MeasureTheory.volume 0 L := hav.intervalIntegrable 0 L
    rw [intervalIntegral.integral_sub hgInt hvInt, intervalIntegral.integral_const_mul] at h
    simpa [hv0] using h
  have hvL : 0 ≤ v L := by
    rw [hvEq]
    apply intervalIntegral.integral_nonneg hL
    intro s hs
    exact mul_nonneg (Real.exp_nonneg _) (hgn (L - s))
  have hdouble : (∫ u in (0 : ℝ)..L, ∫ s in (0 : ℝ)..u,
      Real.exp (-a * s) * g (u - s)) = ∫ x in (0 : ℝ)..L, v x := by
    apply intervalIntegral.integral_congr
    intro u _
    exact (hvEq u).symm
  have hmul : a * (∫ x in (0 : ℝ)..L, v x) ≤ ∫ x in (0 : ℝ)..L, g x := by
    nlinarith [hFTC, hvL]
  constructor
  · exact hvcont.congr (fun x => hvEq x)
  · calc
      (∫ u in (0 : ℝ)..L, ∫ s in (0 : ℝ)..u, Real.exp (-a * s) * g (u - s))
          = ∫ x in (0 : ℝ)..L, v x := hdouble
      _ ≤ (∫ x in (0 : ℝ)..L, g x) / a := by
            apply (le_div_iff₀ ha).2
            simpa [mul_comm] using hmul
      _ = a⁻¹ * ∫ x in (0 : ℝ)..L, g x := by field_simp [ha.ne']

private theorem prod_erase_succ_factor {r : ℕ} (c : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    (∏ j ∈ Finset.univ.erase k.succ, (c j)⁻¹) =
      (c 0)⁻¹ * ∏ i ∈ Finset.univ.erase k, (c i.succ)⁻¹ := by
  let e : Fin (r + 1) ↪ Fin (r + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hnot : (0 : Fin (r + 2)) ∉ Finset.univ.map e := by simp [e]
  have hnot' : (0 : Fin (r + 2)) ∉ (Finset.univ.erase k).map e := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, hi, heq⟩
    apply hnot
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, heq⟩
  have hmap : (Finset.univ.erase k).map e = (Finset.univ.map e).erase k.succ := by
    simpa [e] using (Finset.map_erase e (Finset.univ : Finset (Fin (r + 1))) k).symm
  have hset : Finset.univ.erase k.succ =
      Finset.cons 0 ((Finset.univ.erase k).map e) hnot' := by
    rw [Fin.univ_succ (r + 1)]
    rw [Finset.erase_cons_of_ne hnot (Ne.symm (Fin.succ_ne_zero k))]
    simpa only [hmap]
  rw [hset]
  rw [Finset.prod_cons]
  rw [Finset.prod_map]
  rfl

private def ConvSupBound (r : ℕ) : Prop :=
  ∀ (c : Fin (r + 1) → ℝ) (k : Fin (r + 1))
    (hc : ∀ j, 0 ≤ c j) (hpos : ∀ j, j ≠ k → 0 < c j) (L : ℝ),
    0 ≤ L →
    ‖exponentialConvolution (List.ofFn fun j => (c j : ℂ)) (L : ℂ)‖ ≤
      ∏ j ∈ Finset.univ.erase k, (c j)⁻¹

private def ConvIntBound (r : ℕ) : Prop :=
  ∀ (c : Fin (r + 1) → ℝ) (hpos : ∀ j, 0 < c j) (L : ℝ), 0 ≤ L →
    (∫ u in (0 : ℝ)..L,
      ‖exponentialConvolution (List.ofFn fun j => (c j : ℂ)) (u : ℂ)‖) ≤
      ∏ j : Fin (r + 1), (c j)⁻¹

private theorem exponentialConvolution_norm_le_time_integral {r : ℕ} (c : Fin (r + 2) → ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    ‖exponentialConvolution (List.ofFn fun j => (c j : ℂ)) (L : ℂ)‖ ≤
      ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) *
        ‖exponentialConvolution (List.ofFn fun i : Fin (r + 1) => (c i.succ : ℂ))
          ((L - s : ℝ) : ℂ)‖ := by
  have hlist : List.ofFn (fun j : Fin (r + 2) => (c j : ℂ)) =
      (c 0 : ℂ) :: (c (Fin.succ 0) : ℂ) ::
        List.ofFn (fun i : Fin r => (c i.succ.succ : ℂ)) := by
    rw [List.ofFn_succ (f := fun j : Fin (r + 2) => (c j : ℂ))]
    rw [List.ofFn_succ (f := fun i : Fin (r + 1) => (c i.succ : ℂ))]
  rw [hlist, exponentialConvolution_cons_cons_eq_time_real (a := (c 0 : ℂ)) (b := (c (Fin.succ 0) : ℂ))
    (tail := List.ofFn (fun i : Fin r => (c i.succ.succ : ℂ))) hL]
  apply intervalIntegral.norm_integral_le_integral_norm hL |>.trans_eq
  apply intervalIntegral.integral_congr
  intro s _
  simp [Complex.norm_exp]

private theorem exponentialConvolution_bounds_induction : ∀ r : ℕ,
    ConvSupBound r ∧ ConvIntBound r := by
  intro r
  induction r with
  | zero =>
      constructor
      · intro c k hc hpos L hL
        cases k using Fin.cases with
        | zero =>
          have hlist : List.ofFn (fun j : Fin 1 => (c j : ℂ)) = [(c 0 : ℂ)] := by
            rw [List.ofFn_succ]
            simp
          have harg : -c 0 * L ≤ 0 := by
            nlinarith [mul_nonneg (hc 0) hL]
          simpa [hlist, exponentialConvolution, Complex.norm_exp] using (Real.exp_le_one_iff.mpr harg)
        | succ j => exact Fin.elim0 j
      · intro c hpos L hL
        have hlist : List.ofFn (fun j : Fin 1 => (c j : ℂ)) = [(c 0 : ℂ)] := by
          rw [List.ofFn_succ]
          simp
        have hbase := integral_exp_neg_mul_le_inv (hpos 0) hL
        simpa [hlist, exponentialConvolution, Complex.norm_exp] using hbase
  | succ r ih =>
      constructor
      · intro c k hc hpos L hL
        cases k using Fin.cases with
        | zero =>
            let ct : Fin (r + 1) → ℝ := fun i => c i.succ
            let g : ℝ → ℝ := fun u => ‖exponentialConvolution
              (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) (u : ℂ)‖
            have hc' : ∀ j, 0 ≤ ct j := fun j => hc j.succ
            have hpos' : ∀ j, 0 < ct j := by
              intro j
              apply hpos j.succ
              simp
            have hcontConv : Continuous (fun z : ℂ => exponentialConvolution
                (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) z) :=
              (exponentialConvolution_entire r).continuous.comp (continuous_const.prodMk continuous_id)
            have hg : Continuous g := by
              dsimp [g]
              exact (hcontConv.comp Complex.continuous_ofReal).norm
            have htime := exponentialConvolution_norm_le_time_integral c hL
            have hmono : (∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * g (L - s)) ≤
                ∫ s in (0 : ℝ)..L, g (L - s) := by
              apply intervalIntegral.integral_mono_on hL
              · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 L
              · exact (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L
              · intro s hs
                have he : Real.exp (-c 0 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by
                  nlinarith [mul_nonneg (hc 0) hs.1])
                have hg0 : 0 ≤ g (L - s) := norm_nonneg _
                have hprod : 0 ≤ (1 - Real.exp (-c 0 * s)) * g (L - s) :=
                  mul_nonneg (sub_nonneg.mpr he) hg0
                nlinarith
            have hsubst : (∫ s in (0 : ℝ)..L, g (L - s)) = ∫ u in (0 : ℝ)..L, g u := by
              simpa only [sub_self, sub_zero] using
                (intervalIntegral.integral_comp_sub_left (f := g) (d := L)
                  (a := (0 : ℝ)) (b := L))
            have hrest := ih.2 ct hpos' L hL
            have hprod : (∏ j ∈ Finset.univ.erase (0 : Fin (r + 2)), (c j)⁻¹) =
                ∏ i : Fin (r + 1), (ct i)⁻¹ := by
              rw [prod_erase_eq_succAbove]
              simp [ct]
            calc
              ‖exponentialConvolution (List.ofFn fun j : Fin (r + 2) => (c j : ℂ)) (L : ℂ)‖
                  ≤ ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * g (L - s) := htime
              _ ≤ ∫ s in (0 : ℝ)..L, g (L - s) := hmono
              _ = ∫ u in (0 : ℝ)..L, g u := hsubst
              _ ≤ ∏ i : Fin (r + 1), (ct i)⁻¹ := hrest
              _ = ∏ j ∈ Finset.univ.erase (0 : Fin (r + 2)), (c j)⁻¹ := hprod.symm
        | succ k =>
            let ct : Fin (r + 1) → ℝ := fun i => c i.succ
            let g : ℝ → ℝ := fun u => ‖exponentialConvolution
              (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) (u : ℂ)‖
            let M : ℝ := ∏ i ∈ Finset.univ.erase k, (ct i)⁻¹
            have hc' : ∀ j, 0 ≤ ct j := fun j => hc j.succ
            have hpos' : ∀ j, j ≠ k → 0 < ct j := by
              intro j hne
              apply hpos j.succ
              intro heq
              exact hne (Fin.succ_injective (r + 1) heq)
            have hcontConv : Continuous (fun z : ℂ => exponentialConvolution
                (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) z) :=
              (exponentialConvolution_entire r).continuous.comp (continuous_const.prodMk continuous_id)
            have hg : Continuous g := by
              dsimp [g]
              exact (hcontConv.comp Complex.continuous_ofReal).norm
            have htime := exponentialConvolution_norm_le_time_integral c hL
            have hM : 0 ≤ M := by
              dsimp [M]
              apply Finset.prod_nonneg
              intro i hi
              exact inv_nonneg.mpr (hc' i)
            have hmono : (∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * g (L - s)) ≤
                ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * M := by
              apply intervalIntegral.integral_mono_on hL
              · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 L
              · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  continuous_const).intervalIntegrable 0 L
              · intro s hs
                have hrest := ih.1 ct k hc' hpos' (L - s) (by linarith [hs.2])
                have hrest' : g (L - s) ≤ M := by
                  simpa [g, M, ct] using hrest
                exact mul_le_mul_of_nonneg_left hrest' (Real.exp_nonneg _)
            have ha : 0 < c 0 := hpos 0 (Ne.symm (Fin.succ_ne_zero k))
            have hkernel := integral_exp_neg_mul_le_inv ha hL
            have hconst : (∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * M) ≤ M * (c 0)⁻¹ := by
              calc
                (∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * M) =
                    M * ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) := by
                      rw [intervalIntegral.integral_mul_const]
                      ring
                _ ≤ M * (c 0)⁻¹ := mul_le_mul_of_nonneg_left hkernel hM
            have hprod := prod_erase_succ_factor c k
            calc
              ‖exponentialConvolution (List.ofFn fun j : Fin (r + 2) => (c j : ℂ)) (L : ℂ)‖
                  ≤ ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * g (L - s) := htime
              _ ≤ ∫ s in (0 : ℝ)..L, Real.exp (-c 0 * s) * M := hmono
              _ ≤ M * (c 0)⁻¹ := hconst
              _ = (c 0)⁻¹ * M := by ring
              _ = ∏ j ∈ Finset.univ.erase k.succ, (c j)⁻¹ := hprod.symm
      · intro c hpos L hL
        let ct : Fin (r + 1) → ℝ := fun i => c i.succ
        let g : ℝ → ℝ := fun u => ‖exponentialConvolution
          (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) (u : ℂ)‖
        have hpos0 : 0 < c 0 := hpos 0
        have hpos' : ∀ j, 0 < ct j := fun j => hpos j.succ
        have hcontConv : Continuous (fun z : ℂ => exponentialConvolution
            (List.ofFn fun i : Fin (r + 1) => (ct i : ℂ)) z) :=
          (exponentialConvolution_entire r).continuous.comp (continuous_const.prodMk continuous_id)
        have hg : Continuous g := by
          dsimp [g]
          exact (hcontConv.comp Complex.continuous_ofReal).norm
        have haux := exponential_convolution_integral_bound hpos0 hL g hg (fun u => norm_nonneg _)
        have hmainCont : Continuous (fun z : ℂ => exponentialConvolution
            (List.ofFn fun i : Fin (r + 2) => (c i : ℂ)) z) :=
          (exponentialConvolution_entire (r + 1)).continuous.comp (continuous_const.prodMk continuous_id)
        have hmainRealCont : Continuous (fun u : ℝ =>
            ‖exponentialConvolution (List.ofFn fun i : Fin (r + 2) => (c i : ℂ)) (u : ℂ)‖) :=
          (hmainCont.comp Complex.continuous_ofReal).norm
        have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) L,
            ‖exponentialConvolution (List.ofFn fun i : Fin (r + 2) => (c i : ℂ)) (u : ℂ)‖ ≤
              ∫ s in (0 : ℝ)..u, Real.exp (-c 0 * s) * g (u - s) := by
          intro u hu
          simpa [g, ct] using exponentialConvolution_norm_le_time_integral c hu.1
        have hmono : (∫ u in (0 : ℝ)..L,
            ‖exponentialConvolution (List.ofFn fun i : Fin (r + 2) => (c i : ℂ)) (u : ℂ)‖) ≤
              ∫ u in (0 : ℝ)..L, ∫ s in (0 : ℝ)..u, Real.exp (-c 0 * s) * g (u - s) := by
          apply intervalIntegral.integral_mono_on hL
          · exact hmainRealCont.intervalIntegrable 0 L
          · exact haux.1.intervalIntegrable 0 L
          · exact hpoint
        have hrest := ih.2 ct hpos' L hL
        have hprod : (∏ j : Fin (r + 2), (c j)⁻¹) =
            (c 0)⁻¹ * ∏ i : Fin (r + 1), (ct i)⁻¹ := by
          rw [Fin.prod_univ_succ]
        calc
          (∫ u in (0 : ℝ)..L,
              ‖exponentialConvolution (List.ofFn fun i : Fin (r + 2) => (c i : ℂ)) (u : ℂ)‖)
              ≤ ∫ u in (0 : ℝ)..L, ∫ s in (0 : ℝ)..u, Real.exp (-c 0 * s) * g (u - s) := hmono
          _ ≤ (c 0)⁻¹ * ∫ u in (0 : ℝ)..L, g u := haux.2
          _ ≤ (c 0)⁻¹ * ∏ i : Fin (r + 1), (ct i)⁻¹ :=
                mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr (le_of_lt hpos0))
          _ = ∏ j : Fin (r + 2), (c j)⁻¹ := hprod.symm


/- Proof sketch. Induction on `r`, proving simultaneously, for all real `L ≥ 0`,
(P) `‖conv c L‖ ≤ ∏ j ∈ univ.erase k, (c j)⁻¹` for every `k` with `c j > 0` off `k`, and
(Q) `∫ u in 0..L, ‖conv c u‖ ≤ ∏ j, (c j)⁻¹` when all `c j > 0`.
Base `r = 0`: `conv [a] L = exp (-a L)`, of norm `exp (-a L) ≤ 1`; and
`∫ 0..L exp (-a u) ≤ 1 / a`. Step: by `exponentialConvolution_cons_cons_eq_time` (and
`List.ofFn_succ`), `‖conv (a :: rest) L‖ ≤ ∫ s in 0..L, exp (-a s) * ‖conv rest (L - s)‖`.
For `k = 0` bound `exp (-a s) ≤ 1` and use (Q) for `rest` after `s ↦ L - s`
(`intervalIntegral.integral_comp_sub_left`). For `k = k' + 1` bound the rest by (P) and use
`∫ 0..L exp (-a s) ≤ 1 / a`. For (Q) of `a :: rest`, let
`g u = ‖conv rest u‖` (continuous by `exponentialConvolution_entire`) and
`v L = ∫ s in 0..L, exp (-a s) * g (L - s) = exp (-a L) * ∫ w in 0..L, exp (a w) * g w`;
then `v' = g - a v` (product rule, `intervalIntegral.integral_hasDerivAt_right`), `v ≥ 0`,
`v 0 = 0`, so `a * ∫ 0..L v = ∫ 0..L g - v L ≤ ∫ 0..L g` (FTC
`intervalIntegral.integral_eq_sub_of_hasDerivAt`); combine with `‖conv (a :: rest) u‖ ≤ v u`
and `intervalIntegral.integral_mono_on`. -/
/-- With nonnegative real costs, positive off one index `k`, the convolution at a
nonnegative real clock is at most the product of the reciprocal costs off `k`. -/
theorem exponentialConvolution_norm_le_prod (r : ℕ) (c : Fin (r + 1) → ℝ) (k : Fin (r + 1))
    (hc : ∀ j, 0 ≤ c j) (hpos : ∀ j, j ≠ k → 0 < c j) {L : ℝ} (hL : 0 ≤ L) :
    ‖exponentialConvolution (List.ofFn fun j => (c j : ℂ)) (L : ℂ)‖ ≤
      ∏ j ∈ Finset.univ.erase k, (c j)⁻¹ := by
  exact (exponentialConvolution_bounds_induction r).1 c k hc hpos L hL

end Hilbert16.MixedLayers
