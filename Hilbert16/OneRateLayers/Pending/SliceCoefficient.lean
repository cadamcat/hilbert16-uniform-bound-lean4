import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.NormalResidualDefs
/-!
# Coefficients of Taylor slices
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem slice_append_castSucc {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) (i : Fin n) :
    Fin.append μ (fun _ : Fin 1 => j) (Fin.castSucc i) = μ i := by
  change Fin.append μ (fun _ : Fin 1 => j) (Fin.castAdd 1 i) = μ i
  exact Fin.append_left μ (fun _ => j) i

private theorem slice_append_last {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    Fin.append μ (fun _ : Fin 1 => j) (Fin.last n) = j := by
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    ext
    rfl
  rw [hlast, Fin.append_right]

private theorem slice_factorial_eq {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    (∏ i : Fin (n + 1), (((Fin.append μ (fun _ : Fin 1 => j)) i).factorial : ℂ)) =
      (∏ i : Fin n, ((μ i).factorial : ℂ)) * (j.factorial : ℂ) := by
  rw [Fin.prod_univ_castSucc]
  simp only [slice_append_castSucc, slice_append_last]

private theorem slice_word_eq {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    let α : Fin (n + 1) → ℕ := Fin.append μ (fun _ : Fin 1 => j)
    (List.finRange (n + 1)).flatMap (fun i => List.replicate (α i) i) =
      ((List.finRange n).flatMap (fun i => List.replicate (μ i) i)).map Fin.castSucc ++
        List.replicate j (Fin.last n) := by
  intro α
  have hcast : ∀ i : Fin n, α (Fin.castSucc i) = μ i := slice_append_castSucc μ j
  have hlast : α (Fin.last n) = j := slice_append_last μ j
  simp [α, hcast, hlast, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.map_flatMap]

private def sliceCoordCLM (n : ℕ) : ComplexSpace (n + 1) →L[ℂ] ComplexSpace n × ℂ :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 i))
    (ContinuousLinearMap.proj (Fin.last n))

private theorem sliceCoordCLM_apply (n : ℕ) (Z : ComplexSpace (n + 1)) :
    sliceCoordCLM n Z = (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n)) := rfl

private def slice_snocCLM (n : ℕ) :
    ComplexSpace n →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i))

private theorem slice_snocCLM_apply (n : ℕ) (X : ComplexSpace n) :
    slice_snocCLM n X = Fin.snoc X 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [slice_snocCLM]
  · simp [slice_snocCLM]

private theorem slice_snocCLM_single (n : ℕ) (i : Fin n) :
    slice_snocCLM n (Pi.single i (1 : ℂ)) =
      Pi.single (Fin.castSucc i) 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [slice_snocCLM]
  · by_cases h : k = i
    · subst k
      simp [slice_snocCLM]
    · have h' : k.castSucc ≠ i.castSucc := fun hki => h (Fin.castSucc_inj.mp hki)
      simp [slice_snocCLM, h, h']

private theorem sliceCoordCLM_snoc_add (n : ℕ) (X : ComplexSpace n) (z : ℂ) :
    sliceCoordCLM n (Fin.snoc X 0 + z • Pi.single (Fin.last n) 1) = (X, z) := by
  ext i
  · have hcast : Fin.castAdd 1 i ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_last] at this
      omega
    simp only [sliceCoordCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hcast,
      ite_false, smul_zero, add_zero]
    rw [show Fin.castAdd 1 i = Fin.castSucc i from rfl, Fin.snoc_castSucc]
  · simp only [sliceCoordCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.smul_apply, Pi.single_apply, ite_true, smul_eq_mul, mul_one,
      Fin.snoc_last, zero_add]

private theorem slice_deriv_affine_comp {n : ℕ} {G : ComplexSpace n → ℂ}
    {x v : ComplexSpace n} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace n := fun ζ => x + ζ • v
  have hL : HasDerivAt L v z := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G (x + z • v)) (L z) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := z) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = deriv (G ∘ L) z := rfl
    _ = fderiv ℂ G (x + z • v) v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem slice_replicate_line_deriv {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r, x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        complexProfileJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [complexProfileJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : Filter.EventuallyEq (nhds z)
          (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1)))
          (fun ζ : ℂ => complexProfileJet (List.replicate k i) f
            (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (complexProfileJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate k i)
          _ hy).differentiableAt
      simpa only [List.replicate_succ, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv] using
        (slice_deriv_affine_comp
          (G := complexProfileJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

private theorem slice_fderiv_snoc {n : ℕ} {H : ComplexSpace (n + 1) → ℂ}
    {X : ComplexSpace n} (hH : DifferentiableAt ℂ H (Fin.snoc X 0)) (i : Fin n) :
    fderiv ℂ (fun Y : ComplexSpace n => H (Fin.snoc Y 0)) X (Pi.single i 1) =
      fderiv ℂ H (Fin.snoc X 0) (Pi.single (Fin.castSucc i) 1) := by
  let S := slice_snocCLM n
  have hmap : HasFDerivAt S S X := S.hasFDerivAt
  have hH' : DifferentiableAt ℂ H (S X) := by
    rw [slice_snocCLM_apply]
    exact hH
  have hcomp := hH'.hasFDerivAt.comp X hmap
  have heq : (fun Y : ComplexSpace n => H (Fin.snoc Y 0)) = H ∘ S := by
    funext Y
    change H (Fin.snoc Y 0) = H (S Y)
    rw [slice_snocCLM_apply]
  rw [heq, hcomp.fderiv, ContinuousLinearMap.comp_apply, slice_snocCLM_single,
    slice_snocCLM_apply]

private theorem slice_jet {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (m : ℕ) (w : List (Fin n)) :
    ∀ X : ComplexSpace n, Fin.snoc X (0 : ℂ) ∈ U →
      complexProfileJet w
        (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X =
      complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f
        (Fin.snoc X (0 : ℂ)) := by
  induction w with
  | nil =>
      intro X hX
      rfl
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      have hnear : {Y : ComplexSpace n | Fin.snoc Y (0 : ℂ) ∈ U} ∈ nhds X := by
        let S := slice_snocCLM n
        have hX' : S X ∈ U := by
          simpa [S, slice_snocCLM_apply] using hX
        have hpre := S.continuous.continuousAt.preimage_mem_nhds
            (hU.mem_nhds hX')
        have hpre' : {Y : ComplexSpace n | S Y ∈ U} ∈ nhds X := by
          convert hpre using 1; rfl
        simpa [S, slice_snocCLM_apply] using hpre'
      have hfun : Filter.EventuallyEq (nhds X)
          (complexProfileJet w
            (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))))
          (fun Y => complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [Hilbert16.AdditivePrimitives.coordDeriv, hfun.fderiv_eq]
      have hG : DifferentiableAt ℂ
          (complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f) (Fin.snoc X (0 : ℂ)) := by
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (List.map Fin.castSucc w ++ List.replicate m (Fin.last n))
          (Fin.snoc X (0 : ℂ)) hX).differentiableAt
      rw [slice_fderiv_snoc hG i]
      rfl

private theorem slice_jet_analytic {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (m : ℕ) :
    AnalyticOnNhd ℂ (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ)))
      {Y : ComplexSpace n | Fin.snoc Y (0 : ℂ) ∈ U} := by
  intro X hX
  have hJet := Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
    (List.replicate m (Fin.last n)) (Fin.snoc X (0 : ℂ)) hX
  let S := slice_snocCLM n
  have hJet' : AnalyticAt ℂ (complexProfileJet (List.replicate m (Fin.last n)) f) (S X) := by
    simpa only [S, slice_snocCLM_apply] using hJet
  have hMap : AnalyticAt ℂ (fun Y : ComplexSpace n => S Y) X := S.analyticAt X
  have hcomp := AnalyticAt.comp
    (g := complexProfileJet (List.replicate m (Fin.last n)) f)
    (f := fun Y : ComplexSpace n => S Y) (x := X) hJet' hMap
  have hEq : Filter.EventuallyEq (nhds X)
      (fun Y : ComplexSpace n =>
        complexProfileJet (List.replicate m (Fin.last n)) f (S Y))
      (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
    filter_upwards with Y
    rw [slice_snocCLM_apply]
  exact hcomp.congr hEq

private theorem slice_inner_jet {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : ComplexSpace n × ℂ → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hG_an : AnalyticOnNhd ℂ (fun Z => g (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n))) U)
    (E : ComplexSpace n)
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r, Fin.snoc E 0 + z • Pi.single (Fin.last n) 1 ∈ U)
    (j : ℕ) :
    iteratedDeriv j (fun h => g (E, h)) 0 =
      complexProfileJet (List.replicate j (Fin.last n))
        (fun Z => g (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n))) (Fin.snoc E 0) := by
  have hderiv := slice_replicate_line_deriv hG_an (Fin.last n) (Fin.snoc E 0) hline j 0
    (Metric.mem_ball_self hr)
  simp only [zero_smul, add_zero] at hderiv
  have hfun_eq : (fun ζ : ℂ => g (sliceCoordCLM n (Fin.snoc E 0 + ζ • Pi.single (Fin.last n) 1))) =
      (fun h => g (E, h)) := by
    funext ζ
    rw [sliceCoordCLM_snoc_add]
  exact (congrArg (fun F => iteratedDeriv j F 0) hfun_eq).symm.trans hderiv

/- Proof sketch. Write `G Z = g (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n))`. The word of `Fin.append μ (fun _ => j)` is `wordE ++ replicate j (Fin.last n)` (`List.finRange_succ`/`Fin.castAdd` reindexing, `List.flatMap_append`), so `complexProfileJet_append` splits the jet as `complexProfileJet wordE (complexProfileJet (replicate j last) G)`. The inner jet at points `Fin.snoc E 0` is `iteratedDeriv j (fun h => g (E, h)) 0` (induction on `j`: `fderiv` in the direction `Pi.single (Fin.last n) 1` is the one-variable derivative in the last coordinate; uses analyticity near `(E, 0)`), and the outer jet along `wordE` of a function of `E` alone (pulled back along `Fin.castAdd`) equals the jet in `ComplexSpace n` (directions `Pi.single (Fin.castAdd 1 i) 1` correspond to `Pi.single i 1`). Factorials: `∏ over Fin (n+1)` of `Fin.append` is the product over `Fin n` times `j!` (`Fin.prod_univ_castSucc`). -/
/-- The multi-index coefficient of a Taylor slice in the last variable is the joint coefficient with that degree appended. -/
theorem multiTaylorCoefficient_slice {n : ℕ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {g : ComplexSpace n × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ Metric.ball 0 r))
    (j : ℕ) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun E => iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ)) μ =
      multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        g (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n))) (Fin.append μ (fun _ : Fin 1 => j)) := by
  let G : ComplexSpace (n + 1) → ℂ := fun Z => g (fun i => Z (Fin.castAdd 1 i), Z (Fin.last n))
  let V : Set (ComplexSpace n × ℂ) := Metric.ball 0 ρ ×ˢ Metric.ball 0 r
  have hV_open : IsOpen V := IsOpen.prod Metric.isOpen_ball Metric.isOpen_ball
  let U : Set (ComplexSpace (n + 1)) := (sliceCoordCLM n) ⁻¹' V
  have hU_open : IsOpen U := hV_open.preimage (sliceCoordCLM n).continuous
  have hG_an : AnalyticOnNhd ℂ G U := by
    have hcomp : G = g ∘ (sliceCoordCLM n) := rfl
    rw [hcomp]
    exact hg.comp ((sliceCoordCLM n).analyticOnNhd U) (fun _ h => h)
  let w_μ := (List.finRange n).flatMap (fun i => List.replicate (μ i) i)
  let α : Fin (n + 1) → ℕ := Fin.append μ (fun _ : Fin 1 => j)
  let w_α := (List.finRange (n + 1)).flatMap (fun i => List.replicate (α i) i)
  have hw_eq : w_α = w_μ.map Fin.castSucc ++ List.replicate j (Fin.last n) :=
    slice_word_eq μ j
  have hsnoc_mem : ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ, Fin.snoc E (0 : ℂ) ∈ U := by
    intro E hE
    have hprod : (E, (0 : ℂ)) ∈ V := ⟨hE, Metric.mem_ball_self hr⟩
    have heq := sliceCoordCLM_snoc_add n E 0
    simp only [zero_smul, add_zero] at heq
    rw [Set.mem_preimage, heq]
    exact hprod
  have h0_ball : (0 : ComplexSpace n) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have h0_mem : Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) (0 : ComplexSpace n) (0 : ℂ) ∈ U :=
    hsnoc_mem 0 h0_ball
  have h0_snoc : (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) (0 : ComplexSpace n) (0 : ℂ) :
      ComplexSpace (n + 1)) = 0 := by
    rw [← slice_snocCLM_apply, map_zero]
  have hinner_eq : ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ,
      iteratedDeriv j (fun h => g (E, h)) 0 =
        complexProfileJet (List.replicate j (Fin.last n)) G (Fin.snoc E 0) := by
    intro E hE
    have hline : ∀ z ∈ Metric.ball (0 : ℂ) r, Fin.snoc E 0 + z • Pi.single (Fin.last n) 1 ∈ U := by
      intro z hz
      have hprod : (E, z) ∈ V := ⟨hE, hz⟩
      have heq := sliceCoordCLM_snoc_add n E z
      rw [Set.mem_preimage, heq]
      exact hprod
    exact slice_inner_jet hr hG_an E hline j
  let c : ℂ := ((j.factorial : ℂ)⁻¹)
  let f_slice : ComplexSpace n → ℂ :=
    fun E => iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ)
  let H : ComplexSpace (n + 1) → ℂ := complexProfileJet (List.replicate j (Fin.last n)) G
  let f_jet : ComplexSpace n → ℂ := fun E => H (Fin.snoc E 0)
  have hf_eq : ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ, f_slice E = c * f_jet E := by
    intro E hE
    dsimp [f_slice, f_jet, H, c]
    rw [hinner_eq E hE, div_eq_inv_mul]
  have hjet_congr := Hilbert16.AdditivePrimitives.complexProfileJet_congr
    Metric.isOpen_ball hf_eq w_μ 0 h0_ball
  have hjet_an_full := slice_jet_analytic hG_an j
  have hsubset : Metric.ball (0 : ComplexSpace n) ρ ⊆ {Y | Fin.snoc Y 0 ∈ U} := hsnoc_mem
  have hjet_an : AnalyticOnNhd ℂ f_jet (Metric.ball 0 ρ) := hjet_an_full.mono hsubset
  have hconst := Hilbert16.AdditivePrimitives.complexProfileJet_const_mul
    Metric.isOpen_ball hjet_an c w_μ 0 h0_ball
  have hslice := slice_jet hG_an hU_open j w_μ 0 h0_mem
  rw [h0_snoc] at hslice
  have hjet_fslice : complexProfileJet w_μ f_slice 0 = c * complexProfileJet w_α G 0 := by
    rw [hjet_congr, hconst, hslice, ← hw_eq]
  unfold multiTaylorCoefficient
  dsimp [f_slice] at hjet_fslice
  rw [hjet_fslice, slice_factorial_eq μ j]
  rw [show c = (j.factorial : ℂ)⁻¹ from rfl]
  rw [inv_mul_eq_div, div_div, mul_comm (j.factorial : ℂ)]

end Hilbert16.OneRateLayers
