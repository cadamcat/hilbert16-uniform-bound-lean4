import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.AdditiveA.Pending.SliceFDeriv
/-! # Taylor coefficients of a jointly analytic function depend analytically on the parameter -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter
open scoped Topology

private def sliceTaylorPartial (f : ℂ × ℂ → ℂ) : ℕ → (ℂ × ℂ → ℂ)
  | 0 => f
  | n + 1 => fun p => fderiv ℂ (sliceTaylorPartial f n) p (0, 1)

private def sliceTaylorFirstPartial (f : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun p => fderiv ℂ f p (1, 0)

private theorem sliceTaylorPartial_analytic {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (n : ℕ) :
    AnalyticOnNhd ℂ (sliceTaylorPartial f n) U := by
  induction n with
  | zero => simpa [sliceTaylorPartial] using hf
  | succ n ih =>
      have hderiv := ih.fderiv_of_isOpen hU
      exact (ContinuousLinearMap.apply ℂ (Fₗ := ℂ) (0, 1)).comp_analyticOnNhd hderiv

private theorem sliceTaylorFirstPartial_analytic {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sliceTaylorFirstPartial f) U := by
  exact (ContinuousLinearMap.apply ℂ (Fₗ := ℂ) (1, 0)).comp_analyticOnNhd
    (hf.fderiv_of_isOpen hU)

private theorem sliceTaylorPartial_eqOn {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (u : ℂ) (n : ℕ) :
    EqOn (iteratedDeriv n (fun h => f (u, h))) (fun h => sliceTaylorPartial f n (u, h))
      {h | (u, h) ∈ U} := by
  induction n with
  | zero =>
      intro h hh
      rfl
  | succ n ih =>
      let V : Set ℂ := {h | (u, h) ∈ U}
      have hV : IsOpen V := by
        apply hU.preimage
        fun_prop
      intro h hh
      rw [iteratedDeriv_succ]
      calc
        deriv (iteratedDeriv n (fun t => f (u, t))) h =
            derivWithin (iteratedDeriv n (fun t => f (u, t))) V h := by
              rw [derivWithin_of_isOpen hV hh]
        _ = derivWithin (fun t => sliceTaylorPartial f n (u, t)) V h :=
              derivWithin_congr ih (ih hh)
        _ = deriv (fun t => sliceTaylorPartial f n (u, t)) h :=
              derivWithin_of_isOpen hV hh
        _ = sliceTaylorPartial f (n + 1) (u, h) := by
              have hanalytic := sliceTaylorPartial_analytic hU hf n (u, h) hh
              have houter : HasFDerivAt (sliceTaylorPartial f n)
                  (fderiv ℂ (sliceTaylorPartial f n) (u, h)) (u, h) :=
                hanalytic.differentiableAt.hasFDerivAt
              let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inr ℂ ℂ ℂ
              have hL : HasFDerivAt (fun t : ℂ => L t) L h := L.hasFDerivAt
              have hline : HasFDerivAt (fun t : ℂ => (u, t)) L h := by
                convert hL.const_add (u, 0) using 1 <;> ext <;> simp [L]
              have hcomp := HasFDerivAt.comp h houter hline
              simpa [sliceTaylorPartial, L, ContinuousLinearMap.comp_apply, Function.comp_def]
                using hcomp.hasDerivAt.deriv

private theorem sliceTaylorMixedPartial {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ n p, p ∈ U →
      fderiv ℂ (sliceTaylorPartial f n) p (1, 0) =
        sliceTaylorPartial (sliceTaylorFirstPartial f) n p := by
  intro n
  induction n with
  | zero =>
      intro p hp
      rfl
  | succ n ih =>
      intro p hp
      have hpartial : AnalyticOnNhd ℂ (sliceTaylorPartial f n) U :=
        sliceTaylorPartial_analytic hU hf n
      have hsecond : AnalyticOnNhd ℂ (fun q => fderiv ℂ (sliceTaylorPartial f n) q) U :=
        hpartial.fderiv_of_isOpen hU
      have hsecondAt : DifferentiableAt ℂ
          (fun q => fderiv ℂ (sliceTaylorPartial f n) q) p :=
        (hsecond p hp).differentiableAt
      have hconstAt : DifferentiableAt ℂ (fun _ : ℂ × ℂ => ((0 : ℂ), (1 : ℂ))) p :=
        differentiableAt_const ((0 : ℂ), (1 : ℂ))
      have hclm := fderiv_clm_apply
        (c := fun q : ℂ × ℂ => fderiv ℂ (sliceTaylorPartial f n) q)
        (u := fun _ : ℂ × ℂ => ((0 : ℂ), (1 : ℂ))) hsecondAt hconstAt
      have hclmEval := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (1, 0)) hclm
      have hleft : fderiv ℂ (sliceTaylorPartial f (n + 1)) p (1, 0) =
          fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (1, 0) (0, 1) := by
        simpa [sliceTaylorPartial, fderiv_const_apply] using hclmEval
      have hsymm := (hpartial p hp).contDiffAt.isSymmSndFDerivAt_of_omega
      have hcommute : fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (1, 0) (0, 1) =
          fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (0, 1) (1, 0) :=
        hsymm (1, 0) (0, 1)
      have hclm' := fderiv_clm_apply
        (c := fun q : ℂ × ℂ => fderiv ℂ (sliceTaylorPartial f n) q)
        (u := fun _ : ℂ × ℂ => ((1 : ℂ), (0 : ℂ))) hsecondAt
        (differentiableAt_const ((1 : ℂ), (0 : ℂ)))
      have hclmEval' := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) hclm'
      have hright' :
          fderiv ℂ (fun q => fderiv ℂ (sliceTaylorPartial f n) q (1, 0)) p (0, 1) =
            fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (0, 1) (1, 0) := by
        simpa [fderiv_const_apply] using hclmEval'
      have hnear :
          (fun q => fderiv ℂ (sliceTaylorPartial f n) q (1, 0)) =ᶠ[𝓝 p]
            fun q => sliceTaylorPartial (sliceTaylorFirstPartial f) n q := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih q hq
      have hderivEq := hnear.fderiv_eq (𝕜 := ℂ)
      have hright : fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n) · (1, 0)) p (0, 1) =
          sliceTaylorPartial (sliceTaylorFirstPartial f) (n + 1) p := by
        have h := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) hderivEq
        simpa [sliceTaylorPartial] using h
      calc
        fderiv ℂ (sliceTaylorPartial f (n + 1)) p (1, 0) =
            fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (1, 0) (0, 1) := hleft
        _ = fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n)) p (0, 1) (1, 0) := hcommute
        _ = fderiv ℂ (fderiv ℂ (sliceTaylorPartial f n) · (1, 0)) p (0, 1) := hright'.symm
        _ = sliceTaylorPartial (sliceTaylorFirstPartial f) (n + 1) p := hright

private theorem sliceTaylorFirstPartial_eq_deriv {U : Set (ℂ × ℂ)}
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {u h : ℂ} (hp : (u, h) ∈ U) :
    sliceTaylorFirstPartial f (u, h) = deriv (fun t => f (t, h)) u := by
  have houter : HasFDerivAt f (fderiv ℂ f (u, h)) (u, h) :=
    (hf (u, h) hp).differentiableAt.hasFDerivAt
  let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inl ℂ ℂ ℂ
  have hL : HasFDerivAt (fun t : ℂ => L t) L u := L.hasFDerivAt
  have hline : HasFDerivAt (fun t : ℂ => (t, h)) L u := by
    convert hL.const_add (0, h) using 1 <;> ext <;> simp [L]
  have hcomp := HasFDerivAt.comp u houter hline
  simpa [sliceTaylorFirstPartial, L, ContinuousLinearMap.comp_apply, Function.comp_def]
    using hcomp.hasDerivAt.deriv.symm

/- Proof sketch. Generalize to every point `(u₀, h₀) ∈ U` and induct on `k`, with the
statement `HasDerivAt (fun u => iteratedDeriv k (fun h => G (u, h)) h₀)
(iteratedDeriv k (fun h => deriv (fun u => G (u, h)) u₀) h₀) u₀` together with the joint
analyticity on `U` of `Φ_k (u, h) = iteratedDeriv k (fun h' => G (u, h')) h` and of
`Ψ_k (u, h) = iteratedDeriv k (fun h' => deriv (fun u' => G (u', h')) u) h`
(`Φ_{k+1} (q) = fderiv ℂ Φ_k q (0, 1)` near each point of `U`, `AnalyticOnNhd.fderiv`).
Step: `iteratedDeriv (k + 1) φ h₀ = deriv (iteratedDeriv k φ) h₀` (`iteratedDeriv_succ`), and
the mixed partials of the analytic `Φ_k` commute (`hasDerivAt_fderiv_slice` with `E = ℂ`, after
swapping the factors, or directly `ContDiffAt.isSymmSndFDerivAt_of_omega`); by the induction
hypothesis `∂_u Φ_k = Ψ_k` near `(u₀, h₀)`. Only the germs at `h₀` matter
(`Filter.EventuallyEq.iteratedDeriv_eq` / `Filter.EventuallyEq.deriv_eq`). -/
/-- The `k`-th derivative in `h` at `0` of a function jointly analytic near
`(0, 0)` is differentiable in the parameter at `0`, with derivative the `k`-th
`h`-derivative of the parameter derivative. -/
theorem hasDerivAt_iteratedDeriv_slice {G : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hG : AnalyticOnNhd ℂ G U) (h0 : ((0 : ℂ), (0 : ℂ)) ∈ U) (k : ℕ) :
    HasDerivAt (fun u => iteratedDeriv k (fun h => G (u, h)) 0)
      (iteratedDeriv k (fun h => deriv (fun u => G (u, h)) 0) 0) 0 := by
  let DG : ℂ × ℂ → ℂ := sliceTaylorFirstPartial G
  have hDG : AnalyticOnNhd ℂ DG U := sliceTaylorFirstPartial_analytic hU hG
  have hPhi : AnalyticOnNhd ℂ (sliceTaylorPartial G k) U :=
    sliceTaylorPartial_analytic hU hG k
  have hVopen : IsOpen {u : ℂ | (u, (0 : ℂ)) ∈ U} := by
    apply hU.preimage
    fun_prop
  have hLhs :
      (fun u => iteratedDeriv k (fun h => G (u, h)) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun u => sliceTaylorPartial G k (u, 0) := by
    filter_upwards [hVopen.mem_nhds (by simpa using h0)] with u hu
    have hu0 : (0 : ℂ) ∈ {h | (u, h) ∈ U} := by simpa using hu
    exact (sliceTaylorPartial_eqOn hU hG u k) hu0
  have hTarget :
      (fun h => deriv (fun u => G (u, h)) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun h => DG (0, h) := by
    have hHopen : IsOpen {h : ℂ | ((0 : ℂ), h) ∈ U} := by
      apply hU.preimage
      fun_prop
    filter_upwards [hHopen.mem_nhds (by simpa using h0)] with h hh
    exact (sliceTaylorFirstPartial_eq_deriv (U := U) hG (u := (0 : ℂ)) (h := h) hh).symm
  have hJetTarget := hTarget.iteratedDeriv_eq k
  have hSliceD := (sliceTaylorPartial_eqOn hU hDG (0 : ℂ) k) (by simpa using h0)
  have hCoeff :
      fderiv ℂ (sliceTaylorPartial G k) ((0 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ)) =
        iteratedDeriv k (fun h => deriv (fun u => G (u, h)) 0) 0 := by
    calc
      fderiv ℂ (sliceTaylorPartial G k) ((0 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ)) =
          sliceTaylorPartial DG k ((0 : ℂ), (0 : ℂ)) :=
        sliceTaylorMixedPartial hU hG k ((0 : ℂ), (0 : ℂ)) h0
      _ = iteratedDeriv k (fun h => DG (0, h)) 0 := hSliceD.symm
      _ = iteratedDeriv k (fun h => deriv (fun u => G (u, h)) 0) 0 := hJetTarget.symm
  have houter : HasFDerivAt (sliceTaylorPartial G k)
      (fderiv ℂ (sliceTaylorPartial G k) (0, 0)) (0, 0) :=
    (hPhi (0, 0) h0).differentiableAt.hasFDerivAt
  let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inl ℂ ℂ ℂ
  have hL : HasFDerivAt (fun u : ℂ => L u) L 0 := L.hasFDerivAt
  have hline : HasFDerivAt (fun u : ℂ => (u, 0)) L 0 := by
    convert hL.const_add (0, 0) using 1 <;> ext <;> simp [L]
  have hcomp := HasFDerivAt.comp (f := fun u : ℂ => (u, 0)) (x := (0 : ℂ))
    houter hline
  have hPhiDeriv : HasDerivAt (fun u => sliceTaylorPartial G k (u, 0))
      (fderiv ℂ (sliceTaylorPartial G k) (0, 0) (1, 0)) 0 := by
    simpa [L, ContinuousLinearMap.comp_apply, Function.comp_def] using hcomp.hasDerivAt
  exact (hPhiDeriv.congr_deriv hCoeff).congr_of_eventuallyEq hLhs

end Hilbert16.AdditiveA
