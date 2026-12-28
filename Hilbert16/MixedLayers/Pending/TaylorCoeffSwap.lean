import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

 /-- Commutation of normalized Taylor extraction in the two scalar arguments. Source: `08-mixed.tex:529–553,737–746`.

Represent f by its local two-variable power series, or use symmetry of iterated Frechet derivatives at the analytic point. Partial derivatives commute; the scalar factorial normalizations commute too. Constants: only a local neighborhood of (0,0), u and q fixed, no global polydisc. -/
theorem taylorCoeffTwo_swap (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f (0, 0)) (u q : ℕ) :
    iteratedDeriv q (fun h => iteratedDeriv u (fun w => f (w, h)) 0 / (u.factorial : ℂ)) 0 /
      (q.factorial : ℂ) = taylorCoeffTwo f u q := by
  let pairDir : (ℂ × ℂ) → ((ℂ × ℂ) → ℂ) → (ℂ × ℂ) → ℂ :=
    fun v F x => fderiv ℂ F x v
  let pairDirIter (v : ℂ × ℂ) (n : ℕ) (F : (ℂ × ℂ) → ℂ) := (pairDir v)^[n] F
  have hPairDirIterZero (v : ℂ × ℂ) (F : (ℂ × ℂ) → ℂ) : pairDirIter v 0 F = F := by
    simp [pairDirIter]
  have hPairDirIterSucc (v : ℂ × ℂ) (n : ℕ) (F : (ℂ × ℂ) → ℂ) :
      pairDirIter v (n + 1) F = pairDir v (pairDirIter v n F) := by
    simp [pairDirIter, Function.iterate_succ_apply']
  have hPairDirIter_analytic {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : (ℂ × ℂ) → ℂ}
      (hF : AnalyticOnNhd ℂ F U) (v : ℂ × ℂ) (n : ℕ) :
      AnalyticOnNhd ℂ (pairDirIter v n F) U := by
    induction n with
    | zero => rw [hPairDirIterZero]; exact hF
    | succ n ih =>
        rw [hPairDirIterSucc]
        change AnalyticOnNhd ℂ (fun x => fderiv ℂ (pairDirIter v n F) x v) U
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd (ih.fderiv_of_isOpen hU)
  have hPairDirEvalDeriv {F : (ℂ × ℂ) → ℂ} {x : ℂ × ℂ} (v w : ℂ × ℂ)
      (hF : DifferentiableAt ℂ (fderiv ℂ F) x) :
      fderiv ℂ (fun y => fderiv ℂ F y w) x v = fderiv ℂ (fderiv ℂ F) x v w := by
    let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ w
    have hc : DifferentiableAt ℂ (fun _ : ℂ × ℂ => ev) x := differentiableAt_const _
    have h := fderiv_clm_apply hc hF
    have h' :
        fderiv ℂ (fun y => fderiv ℂ F y w) x = ev.comp (fderiv ℂ (fderiv ℂ F) x) := by
      simpa [ev] using h
    have h'' := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) h'
    simpa [ev, ContinuousLinearMap.comp_apply] using h''
  have hPairDirCommuteAt {U : Set (ℂ × ℂ)} {F : (ℂ × ℂ) → ℂ}
      (hF : AnalyticOnNhd ℂ F U) {x : ℂ × ℂ} (hx : x ∈ U) (v w : ℂ × ℂ) :
      pairDir v (pairDir w F) x = pairDir w (pairDir v F) x := by
    have hFderiv : DifferentiableAt ℂ (fderiv ℂ F) x := (hF x hx).fderiv.differentiableAt
    have hC : ContDiffAt ℂ (⊤ : ℕ∞) F x := (hF x hx).contDiffAt
    have hs : IsSymmSndFDerivAt ℂ F x := hC.isSymmSndFDerivAt (by simp)
    change fderiv ℂ (fun y => fderiv ℂ F y w) x v =
      fderiv ℂ (fun y => fderiv ℂ F y v) x w
    rw [hPairDirEvalDeriv v w hFderiv, hPairDirEvalDeriv w v hFderiv]
    exact hs.eq v w
  have hPairDirCommuteIter {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : (ℂ × ℂ) → ℂ}
      (hF : AnalyticOnNhd ℂ F U) (v w : ℂ × ℂ) (n : ℕ) :
      ∀ x ∈ U, pairDir v (pairDirIter w n F) x = pairDirIter w n (pairDir v F) x := by
    induction n with
    | zero =>
        intro x hx
        rw [hPairDirIterZero]
        rfl
    | succ n ih =>
        intro x hx
        have hG : AnalyticOnNhd ℂ (pairDirIter w n F) U :=
          hPairDirIter_analytic hU hF w n
        have heq : pairDir v (pairDirIter w n F) =ᶠ[𝓝 x]
            pairDirIter w n (pairDir v F) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact ih y hy
        calc
          pairDir v (pairDirIter w (n + 1) F) x =
              pairDir w (pairDir v (pairDirIter w n F)) x := by
            rw [hPairDirIterSucc]
            exact hPairDirCommuteAt hG hx v w
          _ = pairDir w (pairDirIter w n (pairDir v F)) x := by
            have hd := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L w) heq.fderiv_eq
            simpa [pairDir] using hd
          _ = pairDirIter w (n + 1) (pairDir v F) x := by
            rw [hPairDirIterSucc]
  have hPairDirIterCommute {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : (ℂ × ℂ) → ℂ}
      (hF : AnalyticOnNhd ℂ F U) (v w : ℂ × ℂ) (p q : ℕ) :
      ∀ x ∈ U, pairDirIter v p (pairDirIter w q F) x =
        pairDirIter w q (pairDirIter v p F) x := by
    induction p with
    | zero =>
        intro x hx
        rw [hPairDirIterZero, hPairDirIterZero]
    | succ p ih =>
        intro x hx
        have heq : pairDirIter v p (pairDirIter w q F) =ᶠ[𝓝 x]
            pairDirIter w q (pairDirIter v p F) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact ih y hy
        calc
          pairDirIter v (p + 1) (pairDirIter w q F) x =
              pairDir v (pairDirIter v p (pairDirIter w q F)) x := by
            rw [hPairDirIterSucc]
          _ = pairDir v (pairDirIter w q (pairDirIter v p F)) x := by
            have hd := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) heq.fderiv_eq
            simpa [pairDir] using hd
          _ = pairDirIter w q (pairDirIter v (p + 1) F) x := by
            have hG : AnalyticOnNhd ℂ (pairDirIter v p F) U :=
              hPairDirIter_analytic hU hF v p
            calc
              pairDir v (pairDirIter w q (pairDirIter v p F)) x =
                  pairDirIter w q (pairDir v (pairDirIter v p F)) x :=
                hPairDirCommuteIter hU hG v w q x hx
              _ = pairDirIter w q (pairDirIter v (p + 1) F) x := by
                rw [hPairDirIterSucc]
  have hPairDirIterLine {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : (ℂ × ℂ) → ℂ}
      (hF : AnalyticOnNhd ℂ F U) (v x : ℂ × ℂ) {z : ℂ}
      (hz : x + z • v ∈ U) (n : ℕ) :
      iteratedDeriv n (fun t : ℂ => F (x + t • v)) z = pairDirIter v n F (x + z • v) := by
    induction n generalizing z with
    | zero => rw [hPairDirIterZero]; rfl
    | succ n ih =>
        rw [iteratedDeriv_succ]
        have hopen : IsOpen {t : ℂ | x + t • v ∈ U} := by
          exact hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
        have heq : (iteratedDeriv n (fun t : ℂ => F (x + t • v))) =ᶠ[𝓝 z]
            (fun t : ℂ => pairDirIter v n F (x + t • v)) := by
          filter_upwards [hopen.mem_nhds hz] with t ht
          exact ih ht
        rw [heq.deriv_eq]
        have hJ : DifferentiableAt ℂ (pairDirIter v n F) (x + z • v) :=
          (hPairDirIter_analytic hU hF v n (x + z • v) hz).differentiableAt
        let L : ℂ → (ℂ × ℂ) := fun t => x + t • v
        have hL : HasDerivAt L v z := by
          dsimp [L]
          simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
        have hcomp := HasFDerivAt.comp (x := z) hJ.hasFDerivAt hL.hasFDerivAt
        calc
          deriv (fun t : ℂ => pairDirIter v n F (x + t • v)) z =
              deriv (pairDirIter v n F ∘ L) z := rfl
          _ = fderiv ℂ (pairDirIter v n F) (x + z • v) v := by
            rw [hcomp.hasDerivAt.deriv]
            simp
          _ = pairDirIter v (n + 1) F (x + z • v) := by
            rw [hPairDirIterSucc]
  let pairFirst : ℂ × ℂ := (1, 0)
  let pairSecond : ℂ × ℂ := (0, 1)
  obtain ⟨r, hr, hfU⟩ := hf.exists_ball_analyticOnNhd
  let U : Set (ℂ × ℂ) := Metric.ball ((0, 0) : ℂ × ℂ) r
  have hU : IsOpen U := by exact Metric.isOpen_ball
  have h00 : ((0, 0) : ℂ × ℂ) ∈ U := by
    change ((0, 0) : ℂ × ℂ) ∈ Metric.ball ((0, 0) : ℂ × ℂ) r
    exact Metric.mem_ball_self hr
  have hVsecond : IsOpen {h : ℂ | ((0 : ℂ), h) ∈ U} := by
    change IsOpen ((fun h : ℂ => ((0 : ℂ), h)) ⁻¹' U)
    exact hU.preimage (continuous_const.prodMk continuous_id)
  have hVsecond0 : (0 : ℂ) ∈ {h : ℂ | ((0 : ℂ), h) ∈ U} := by
    simpa using h00
  have hInnerLeft :
      (fun h : ℂ => iteratedDeriv u (fun w => f (w, h)) 0) =ᶠ[𝓝 0]
        (fun h => pairDirIter pairFirst u f (0, h)) := by
    filter_upwards [hVsecond.mem_nhds hVsecond0] with h hh
    have hline : ((0 : ℂ), h) + (0 : ℂ) • pairFirst ∈ U := by
      simpa [pairFirst] using hh
    have h := hPairDirIterLine hU hfU pairFirst (0, h) hline u
    simpa [(show (1 : ℂ) = 1 by rfl), pairFirst, smul_eq_mul] using h
  have hLeftNumerator :
      iteratedDeriv q (fun h => iteratedDeriv u (fun w => f (w, h)) 0) 0 =
        pairDirIter pairSecond q (pairDirIter pairFirst u f) (0, 0) := by
    calc
      _ = iteratedDeriv q (fun h => pairDirIter pairFirst u f (0, h)) 0 :=
        hInnerLeft.iteratedDeriv_eq q
      _ = pairDirIter pairSecond q (pairDirIter pairFirst u f) (0, 0) := by
        have h := hPairDirIterLine hU
          (hPairDirIter_analytic hU hfU pairFirst u) pairSecond ((0, 0) : ℂ × ℂ)
          (by simpa [pairSecond] using h00) q
        simpa [pairSecond] using h
  have hVfirst : IsOpen {w : ℂ | (w, (0 : ℂ)) ∈ U} := by
    change IsOpen ((fun w : ℂ => (w, (0 : ℂ))) ⁻¹' U)
    exact hU.preimage (continuous_id.prodMk continuous_const)
  have hVfirst0 : (0 : ℂ) ∈ {w : ℂ | (w, (0 : ℂ)) ∈ U} := by
    simpa using h00
  have hInnerRight :
      (fun w : ℂ => iteratedDeriv q (fun h => f (w, h)) 0) =ᶠ[𝓝 0]
        (fun w => pairDirIter pairSecond q f (w, 0)) := by
    filter_upwards [hVfirst.mem_nhds hVfirst0] with w hw
    have hline : (w, (0 : ℂ)) + (0 : ℂ) • pairSecond ∈ U := by
      simpa [pairSecond] using hw
    have h := hPairDirIterLine hU hfU pairSecond (w, 0) hline q
    simpa [pairSecond] using h
  have hRightNumerator :
      iteratedDeriv u (fun w => iteratedDeriv q (fun h => f (w, h)) 0) 0 =
        pairDirIter pairFirst u (pairDirIter pairSecond q f) (0, 0) := by
    calc
      _ = iteratedDeriv u (fun w => pairDirIter pairSecond q f (w, 0)) 0 :=
        hInnerRight.iteratedDeriv_eq u
      _ = pairDirIter pairFirst u (pairDirIter pairSecond q f) (0, 0) := by
        have h := hPairDirIterLine hU
          (hPairDirIter_analytic hU hfU pairSecond q) pairFirst ((0, 0) : ℂ × ℂ)
          (by simpa [pairFirst] using h00) u
        simpa [pairFirst] using h
  have hcomm : pairDirIter pairFirst u (pairDirIter pairSecond q f) (0, 0) =
      pairDirIter pairSecond q (pairDirIter pairFirst u f) (0, 0) :=
    hPairDirIterCommute hU hfU pairFirst pairSecond u q (0, 0) h00
  unfold taylorCoeffTwo
  have hscale :
      (fun h : ℂ => iteratedDeriv u (fun w => f (w, h)) 0 / (u.factorial : ℂ)) =
        (fun h => (u.factorial : ℂ)⁻¹ * iteratedDeriv u (fun w => f (w, h)) 0) := by
    funext h
    rw [div_eq_mul_inv]
    ring
  calc
    _ = (u.factorial : ℂ)⁻¹ *
        iteratedDeriv q (fun h => iteratedDeriv u (fun w => f (w, h)) 0) 0 /
          (q.factorial : ℂ) := by
      rw [hscale, iteratedDeriv_const_mul_field]
    _ = iteratedDeriv u (fun w => iteratedDeriv q (fun h => f (w, h)) 0) 0 /
          ((u.factorial : ℂ) * (q.factorial : ℂ)) := by
      rw [hLeftNumerator, hRightNumerator]
      rw [hcomm.symm]
      rw [div_eq_mul_inv]
      ring
    _ = taylorCoeffTwo f u q := rfl

end Hilbert16.MixedLayers
