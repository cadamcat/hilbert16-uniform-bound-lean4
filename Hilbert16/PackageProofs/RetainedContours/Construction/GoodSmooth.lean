import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEst
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
The good contour of the construction is smooth past its start. It is the root of
the band phase equation `θ(u, v) = arccos (ε_j / Λ_j(u))` in the height `v`,
and the phase is strictly increasing in `v` with derivative close to `Λ_j`, so
the implicit function theorem gives a smooth root, which is the chosen one by
uniqueness. Source: 02-flags.tex:581–597, 636–655.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

-- Proof sketch. For u > T.S0 the good height g(u) = T.lroot σ j 0 u is the unique v in (0, 2/Λ_j(u))
-- with th (D σ j) σ j u v = arccos (T.level j 0 u) (`lroot_spec`, strict monotonicity of the phase in v
-- from the angular speed estimates of `H`, as used in `exists_levelRoot`). The map
-- (u, v) ↦ th (D σ j) σ j u v - arccos (T.level j 0 u) is C^∞ near (u, g u) (the determination
-- logarithm is smooth on its open domain, `BandDetermination.logarithm_smooth`; the level is smooth in u
-- through `P.rate`), with ∂_v ≠ 0 there; apply the implicit function theorem
-- (`ImplicitFunctionData` / `HasStrictFDerivAt.implicitFunction`) to get a C^∞ local solution, which equals
-- g near u by uniqueness. Hence g is C^∞ on Ioi T.S0.
theorem good_contDiffOn (T : Setup H) (σ : Bool) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (T.good σ j) (Set.Ioi T.S0) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro u hu
  let g₀ := T.good σ j u
  let x : ℝ × ℝ := (u, g₀)
  have hroot := T.lroot_spec σ j 0 hu
  have hrate : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    change ContDiff ℝ (⊤ : ℕ∞) (deriv (P.referenceLog j))
    simpa [Function.iterate_one] using
      (ContDiff.iterate_deriv 1
        (P.referenceLog_smooth j))
  have hlevel : ContDiffAt ℝ (⊤ : ℕ∞) (T.level j 0) u := by
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun v => T.ε j / P.rate j v) u
    exact contDiffAt_const.div hrate.contDiffAt ((T.reg hu).rate_pos' j).ne'
  have hdom : atHeight σ u g₀ ∈ (D σ j).domain := by
    exact mem_det H σ j (T.start_lt hu)
      (in_range (T.reg hu) T.hw (T.abs_lroot_le σ j 0 hu))
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) ((D σ j).logarithm j) (atHeight σ u g₀) :=
    (((D σ j).logarithm_smooth j).contDiffAt
      ((D σ j).domain_open.mem_nhds hdom)).of_le (by simp)
  have hheight : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => atHeight σ p.1 p.2) x := by
    have hfst : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 : ℂ)) x := by
      convert contDiffAt_fst.continuousLinearMap_comp Complex.ofRealCLM using 1
      funext p
      rfl
    have hsnd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2 : ℂ)) x := by
      convert contDiffAt_snd.continuousLinearMap_comp Complex.ofRealCLM using 1
      funext p
      rfl
    have hmul : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => Complex.I * ((lateralSign σ : ℂ) * (p.2 : ℂ))) x := by
      exact contDiffAt_const.mul (contDiffAt_const.mul hsnd)
    convert hfst.add hmul using 1
    funext p
    simp [atHeight]
  have hlogcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (D σ j).logarithm j (atHeight σ p.1 p.2)) x := by
    exact hlog.comp x hheight
  have him : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((D σ j).logarithm j (atHeight σ p.1 p.2)).im) x := by
    convert hlogcomp.continuousLinearMap_comp Complex.imCLM using 1
    funext p
    exact Complex.imCLM_apply _
  have hphase : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => th (D σ j) σ j p.1 p.2) x := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => lateralSign σ *
        ((D σ j).logarithm j (atHeight σ p.1 p.2)).im) x
    exact contDiffAt_const.mul him
  let q : ℝ × ℝ → ℝ := fun p => Real.cos (th (D σ j) σ j p.1 p.2)
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) q x := by
    dsimp [q]
    exact Real.contDiff_cos.contDiffAt.comp x hphase
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, q p)
  have hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ x := by
    dsimp [Φ]
    exact contDiffAt_fst.prodMk hq
  have hcosroot : q x = T.level j 0 u := by
    dsimp [q, x, g₀, good]
    rw [hroot.2.2]
    exact Real.cos_arccos (by linarith [T.level_pos hu j 0])
      (by linarith [T.level_le hu j 0])
  have hsmall : |g₀| < width / P.rate j u := by
    calc
      |g₀| ≤ 2 / P.rate j u := by
        simpa [g₀, good] using T.abs_lroot_le σ j 0 hu
      _ < width / P.rate j u := by
        apply div_lt_div_of_pos_right _ ((T.reg hu).rate_pos' j)
        linarith [T.hw]
  obtain ⟨slope, hphaseDeriv, hspeed⟩ :=
    th_speed H σ (le_refl j) (T.start_lt hu) hsmall
  have hslope : 0 < slope := by
    have h := abs_le.mp hspeed
    have herr := T.err_le hu
    have hratepos := (T.reg hu).rate_pos' j
    nlinarith
  have hlevelpos := T.level_pos hu j 0
  have htheta_pos : 0 < Real.arccos (T.level j 0 u) :=
    Real.arccos_pos.2 (by linarith [T.level_le hu j 0])
  have htheta_pi : Real.arccos (T.level j 0 u) < Real.pi := by
    have hh := Real.arccos_lt_pi_div_two.2 hlevelpos
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.arccos (T.level j 0 u)) :=
    Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_pi
  have hcurve : HasDerivAt (fun v : ℝ => (u, v)) (0, 1) g₀ := by
    simpa using (hasDerivAt_const g₀ u).prodMk (hasDerivAt_id g₀)
  let Dq : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ q x
  let c : ℝ := Dq (1, 0)
  let d : ℝ := Dq (0, 1)
  have hqcurve : HasDerivAt (fun v : ℝ => q (u, v)) d g₀ := by
    simpa only [Function.comp_def, Dq, d, x] using
      ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt g₀ hcurve)
  have hcoscurve : HasDerivAt (fun v : ℝ => q (u, v))
      (-(Real.sin (th (D σ j) σ j u g₀)) * slope) g₀ := by
    convert (Real.hasDerivAt_cos (th (D σ j) σ j u g₀)).comp g₀ hphaseDeriv using 1 <;> rfl
  have hd : d = -(Real.sin (Real.arccos (T.level j 0 u))) * slope := by
    calc
      d = -(Real.sin (th (D σ j) σ j u g₀)) * slope := hqcurve.unique hcoscurve
      _ = _ := by
        change -(Real.sin (th (D σ j) σ j u (T.lroot σ j 0 u))) * slope = _
        rw [hroot.2.2]
  have hd_ne : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr hsin.ne') hslope.ne'
  have hDq_linear : ∀ p : ℝ × ℝ, Dq p = c * p.1 + d * p.2 := by
    intro p
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    dsimp [c, d]
    ring
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := {
    toLinearEquiv := {
      toFun := fun p => (p.1, c * p.1 + d * p.2)
      invFun := fun p => (p.1, d⁻¹ * (p.2 - c * p.1))
      left_inv := by
        intro p
        ext
        · rfl
        · simp [hd_ne]
      right_inv := by
        intro p
        ext
        · rfl
        · simp [hd_ne]
      map_add' := by
        intro p r
        ext <;> simp <;> ring
      map_smul' := by
        intro a p
        ext <;> simp [smul_eq_mul] <;> ring }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hderiv : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod Dq = (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change Dq p = c * p.1 + d * p.2
      exact hDq_linear p
  have hstrict : HasStrictFDerivAt Φ (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
    have hstrict' : HasStrictFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod Dq) x := by
      simpa only [Φ] using
        (hasStrictFDerivAt_fst.prodMk (hq.hasStrictFDerivAt (by simp)))
    rw [hderiv] at hstrict'
    exact hstrict'
  let e := hstrict.toOpenPartialHomeomorph _
  have he : (e : (ℝ × ℝ) → ℝ × ℝ) = Φ := rfl
  have hsource : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hbase : e x = (u, T.level j 0 u) := by
    rw [he]
    exact Prod.ext rfl hcosroot
  have htarget : (u, T.level j 0 u) ∈ e.target := hbase ▸ e.map_source hsource
  have hinv : e.symm (u, T.level j 0 u) = x := by
    rw [← hbase]
    exact e.left_inv hsource
  have hEderiv : HasFDerivAt (e : (ℝ × ℝ) → ℝ × ℝ)
      (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm (u, T.level j 0 u)) := by
    rw [hinv, he]
    exact hstrict.hasFDerivAt
  have hEsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (e : (ℝ × ℝ) → ℝ × ℝ)
      (e.symm (u, T.level j 0 u)) := by
    rw [hinv, he]
    exact hΦ
  have hInvSmooth : ContDiffAt ℝ (⊤ : ℕ∞) e.symm (u, T.level j 0 u) :=
    e.contDiffAt_symm htarget hEderiv hEsmooth
  have hparam : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : ℝ => (v, T.level j 0 v)) u :=
    contDiffAt_id.prodMk hlevel
  have hlocal : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : ℝ => (e.symm (v, T.level j 0 v)).2) u := by
    convert (hInvSmooth.comp u hparam).continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) using 1
    funext v
    rfl
  have hgood_cont : ContinuousAt (T.good σ j) u :=
    (T.lroot_cont σ j 0).continuousAt (isOpen_Ioi.mem_nhds hu)
  have hroot_cont : ContinuousAt (fun v : ℝ => (v, T.good σ j v)) u :=
    continuousAt_id.prodMk hgood_cont
  have hsource_event : ∀ᶠ v in 𝓝 u, (v, T.good σ j v) ∈ e.source :=
    hroot_cont.preimage_mem_nhds (e.open_source.mem_nhds hsource)
  have hdomain_event : ∀ᶠ v in 𝓝 u, T.S0 < v := isOpen_Ioi.mem_nhds hu
  have hlocal_eq : T.good σ j =ᶠ[𝓝 u]
      (fun v : ℝ => (e.symm (v, T.level j 0 v)).2) := by
    filter_upwards [hdomain_event, hsource_event] with v hv hsrc
    have hrootv := T.lroot_spec σ j 0 hv
    have hcosv : Real.cos (th (D σ j) σ j v (T.good σ j v)) = T.level j 0 v := by
      change Real.cos (th (D σ j) σ j v (T.lroot σ j 0 v)) = _
      rw [hrootv.2.2]
      exact Real.cos_arccos (by linarith [T.level_pos hv j 0])
        (by linarith [T.level_le hv j 0])
    have himage : e (v, T.good σ j v) = (v, T.level j 0 v) := by
      rw [he]
      exact Prod.ext rfl hcosv
    have hinv_v : e.symm (v, T.level j 0 v) = (v, T.good σ j v) := by
      rw [← himage]
      exact e.left_inv hsrc
    exact (congrArg Prod.snd hinv_v).symm
  exact hlocal.congr_of_eventuallyEq hlocal_eq

end Setup

end Hilbert16.PackageProofs.RetainedContours
