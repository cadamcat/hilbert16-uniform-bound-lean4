import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.Shift
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.EndBounds
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDeriv
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
import Hilbert16.TerminalModels.BoundedActionTime
/-!
# Residual additive passages along actual paths: `additive_path_solution`
-/

noncomputable section

set_option maxHeartbeats 4000000

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC normalized_clock)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

private lemma residCharge_eq (D : ℕ) (q : ℚ) (hD : 0 < D) (hq : q ≠ 0)
    (hden : ((D : ℚ) * q).den = 1) :
    (chargeOf D q : ℝ) = (D : ℝ) * |(q : ℝ)| := by
  let r : ℚ := (D : ℚ) * |q|
  have hrden : r.den = 1 := by
    by_cases hqpos : 0 ≤ q
    · simpa [r, abs_of_nonneg hqpos] using hden
    · have hqneg : q < 0 := lt_of_not_ge hqpos
      have hr : r = -((D : ℚ) * q) := by
        dsimp [r]
        rw [abs_of_neg hqneg]
        ring
      rw [hr, Rat.den_neg_eq_den, hden]
  have hrpos : 0 < r := by
    dsimp [r]
    exact mul_pos (by exact_mod_cast hD) (abs_pos.mpr hq)
  have hnum : (r.num : ℚ) = r := (Rat.den_eq_one_iff r).mp hrden
  have hnumpos : 0 < r.num := Rat.num_pos.mpr hrpos
  have hceil : ⌈r⌉ = r.num := by
    calc
      ⌈r⌉ = ⌈(r.num : ℚ)⌉ := congrArg (fun x : ℚ => ⌈x⌉) hnum.symm
      _ = r.num := Int.ceil_intCast r.num
  have hcastInt : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnumpos.le
  have hnatpos : 0 < r.num.toNat := by
    have hne : r.num.toNat ≠ 0 := by
      intro hzero
      have hzeroInt : (r.num.toNat : ℤ) = 0 := by exact_mod_cast hzero
      rw [hcastInt] at hzeroInt
      exact hnumpos.ne' hzeroInt
    exact Nat.pos_iff_ne_zero.mpr hne
  have hcharge : chargeOf D q = r.num.toNat := by
    unfold chargeOf
    rw [show ((D : ℚ) * |q|) = r by rfl, hceil]
    exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hnatpos))
  have hcast : (r.num.toNat : ℚ) = r := by
    calc
      (r.num.toNat : ℚ) = ((r.num.toNat : ℤ) : ℚ) := by norm_cast
      _ = (r.num : ℚ) := by rw [hcastInt]
      _ = r := hnum
  have hrreal : (r : ℝ) = (D : ℝ) * |(q : ℝ)| := by
    simp [r, Rat.cast_abs]
  rw [hcharge, ← hrreal]
  exact_mod_cast hcast

private lemma complex_eq_real_of_im_zero {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [h]

private lemma realExp_mul_three (x y z : ℝ) :
    Real.exp x * Real.exp y * Real.exp z = Real.exp (x + y + z) := by
  calc
    Real.exp x * Real.exp y * Real.exp z = Real.exp x * (Real.exp y * Real.exp z) := by ring
    _ = Real.exp x * Real.exp (y + z) :=
      congrArg (fun t : ℝ => Real.exp x * t) (Real.exp_add y z).symm
    _ = Real.exp (x + (y + z)) := (Real.exp_add x (y + z)).symm
    _ = Real.exp (x + y + z) := by congr 1 <;> ring

private lemma complexify_finAppend {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  funext i
  refine Fin.addCases (m := m) (n := n) (fun j => ?_) (fun j => ?_) i
  · simp [complexify, Fin.append_left]
  · simp [complexify, Fin.append_right]

/- Proof sketch. Put `θ = wAt / D` and `ζ = zAt tr`. By `action_deriv` `θ' = w'/D ≠ 0`, and by
`residual_deriv` with `resid_eq` (residual argument of the realized argument and `ζ(s)`; `|ζ| <`
the state radius `≤ ρ₃`, `small`) `ζ' = κ D Re G(residArg) · θ'` (use `w'(1 + Re ratioA) =
|A| τ' F⁰`, `factorRe`, `diagRe`, and `(1 + ratioA)(F/F⁰ - 1) · F⁰ / (1 + ratioA) = F - F⁰`).
`normalized_clock` on `uIcc tq tp` gives `y` with `y 0 = ζ(tq)`, `y 1 = ζ(tp)` and
`y' u = (θ(tp) - θ(tq)) κ D Re G(residArg(s), ζ(s))` where `(θ(s) - θ(tq))/(θ(tp) - θ(tq)) = u`,
`y u = ζ(s)`. It remains that at that `s` the model arguments of `addBFormula` at `u` are the
residual arguments: (i) the outer endpoint `certOuterEndpoint x = w(tp)/D` (the admitted box gives
`|δ| < 1/4`, `q > 1`, `4q < Q`; `certOuterEndpoint_spec` and strict monotonicity of the action
`W ↦ W + δ q log (W/q)` on `W > q`); so `q + u (p - q) = w(s)/D`; (ii) the pure slots:
`Y_j(s) = Y_j(t)·(w(s)/w(t))^{a_j}` because `X_j h^{a_j} = χ_j (|A| H₀)^{-a_j} w^{a_j}`
(`b_j = 0`; `h > 0`, real `rpow` of real positive bases); (iii) the ratio
`γ/w(s) = δ q / W` (`gamma_const`); (iv) the fast slots:
`X_j h^{a_j} e^{-b_j ζ(s)} = (X_j h^{a_j} e^{-b_j ζ})(t)·(w(s)/w(t))^{a_j} e^{κ b_j (A(s) - A(t))}`
with `A(s) - A(t)` the action increment `= D (A_W(W_s) - A_W(W_t))` and
`κ b_j D = ∓ chargeOf D (b j)` on the left/right side (`hD`: `D b_j` is an integer);
the other list entries are zero; the field `κ D · G` read through `bMap` is `addBFormula`.
Bound: `|y u| = |ζ(s)| <` the state radius by `hz`. -/
/-- Along an actual residual path between a time `tq` of smaller action clock and a
time `tp` of larger action clock, with admitted residual additive point and the
residual from a reference time `tr` below the state radius, the normalized residual
solves the residual additive equation from `ζ(tq)` to `ζ(tp)`.
Source: 10-terminal.tex:486-517. -/
theorem AnnularResidual.additive_path_solution (hc : N.clockPower = 1) (hm : N.statePower = 1)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1) {tq tp tr : ℝ}
    (htq : tq ∈ Icc start finish) (htp : tp ∈ Icc start finish) (htr : tr = tq ∨ tr = tp)
    (hlt : Rd.wAt V curve tq < Rd.wAt V curve tp) {thr amp inRad pSlack : ℝ} (hthr : 1 < thr)
    (hamp : amp ≤ 1 / 8)
    (hx : Rd.addPhysPoint (ampSign N V) D V curve tq tp tr ∈
      admitBox (N.profiles.count + 1) N.profiles.count N.profiles.count N.factor.ordinaryCount
        thr amp inRad pSlack 0 ω₀)
    (hz : ∀ s ∈ uIcc tq tp, |Rd.zAt V curve tr s| < residStateR ρ₁ ρ₃) :
    ∃ y : ℝ → ℝ, y 0 = Rd.zAt V curve tr tq ∧ y 1 = Rd.zAt V curve tr tp ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y
        (addBFormula (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant (ampSign N V) D)
          (Rd.addPhysPoint (ampSign N V) D V curve tq tp tr) t (y t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |y t| < residStateR ρ₁ ρ₃ := by
  classical
  let κ := ampSign N V
  let x := Rd.addPhysPoint κ D V curve tq tp tr
  let S := residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D
  let q := Rd.wAt V curve tq / D
  let Q := Rd.outerAt D V curve tq tp
  let δ := Rd.deltaAt V curve tq
  let T : ℝ → ℝ := fun s => (chartAlong P V curve s).1
  let U : ℝ → ℝ := fun s => (chartAlong P V curve s).2
  let θ : ℝ → ℝ := fun s => Rd.wAt V curve s / D
  let ζ : ℝ → ℝ := Rd.zAt V curve tr
  let θ' : ℝ → ℝ := fun s =>
    if hs : s ∈ uIcc tq tp then
      (Classical.choose (Rd.action_deriv hc hm h s (uIcc_subset_Icc htq htp hs))) / D
    else 0
  let Rfield : ℝ → ℝ := fun s =>
    (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
      Rd.shift (argAt N V curve s) (ζ s : ℂ))).re
  have hIcc : uIcc tq tp ⊆ Icc start finish := uIcc_subset_Icc htq htp
  have htuple : additiveLayout (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount x =
      (q, Q, δ, Rd.slowAmpAt D V curve tq tp,
        Rd.leftAmpAt κ V curve tq tr, Rd.rightAmpAt κ D V curve tq tp tr,
        Rd.zAt V curve tr tq, N.factor.ordinary (A.parameter V)) := by
    simpa [x, q, Q, δ, AnnularResidual.addPhysPoint] using
      (additiveLayout (N.profiles.count + 1) N.profiles.count
        N.profiles.count N.factor.ordinaryCount).apply_symm_apply
        (Rd.wAt V curve tq / D, Rd.outerAt D V curve tq tp, Rd.deltaAt V curve tq,
          Rd.slowAmpAt D V curve tq tp, Rd.leftAmpAt κ V curve tq tr,
          Rd.rightAmpAt κ D V curve tq tp tr, Rd.zAt V curve tr tq,
          N.factor.ordinary (A.parameter V))
  have hclockx : layClock (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount x = q := by
    rw [← additiveLayout_clock, htuple]
  have houterx : layOuter (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount x = Q := by
    rw [← additiveLayout_outer, htuple]
  have hactionx : layAction (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount x = δ := by
    rw [← additiveLayout_action, htuple]
  have hxX : x ∈ admitBox (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount thr amp inRad pSlack 0 ω₀ := by
    simpa [x, κ] using hx
  have hxbox := hxX
  simp only [admitBox, Set.mem_inter_iff, Set.mem_setOf_eq] at hxbox
  rw [hclockx, houterx, hactionx] at hxbox
  have hqThr : thr < q := hxbox.1
  have hqQ : 4 * q < Q := hxbox.2.1
  have hδ : |δ| < amp := hxbox.2.2.1
  have hq : 0 < Rd.wAt V curve tq := by
    have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hqpos : (0 : ℝ) < q := lt_trans (by norm_num) (lt_trans hthr hqThr)
    have hmul := mul_pos hqpos hDreal
    have hqmul : q * (D : ℝ) = Rd.wAt V curve tq := by
      dsimp [q]
      field_simp [ne_of_gt hDreal]
    rwa [hqmul] at hmul
  have hwtp : 0 < Rd.wAt V curve tp := lt_trans hq hlt
  have hqD : 0 < Rd.wAt V curve tq / D := div_pos hq (by exact_mod_cast hD0)
  have hpD : 0 < Rd.wAt V curve tp / D := div_pos hwtp (by exact_mod_cast hD0)
  have hq_lt : 1 < Rd.wAt V curve tq / D := by
    exact lt_trans hthr hqThr
  have hθderiv : ∀ s ∈ uIcc tq tp, HasDerivAt θ (θ' s) s := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hIcc hs)
    let w' := Classical.choose e
    have hw' : HasDerivAt (Rd.wAt V curve) w' s := (Classical.choose_spec e).1
    have hd := hw'.div_const D
    simpa [θ, θ', hs, e, w'] using hd
  have hθderiv_ne : ∀ s ∈ uIcc tq tp, θ' s ≠ 0 := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hIcc hs)
    let w' := Classical.choose e
    have hwne : w' ≠ 0 := (Classical.choose_spec e).2.1
    have hθ' : θ' s = w' / D := by simp [θ', hs, e, w']
    rw [hθ']
    exact div_ne_zero hwne (ne_of_gt (by exact_mod_cast hD0))
  have htheta_ne : tq ≠ tp := by
    intro hEq
    subst tp
    exact (lt_irrefl _ hlt)
  have hgamma : ∀ s ∈ Icc start finish, Rd.gammaAt V curve s = Rd.gammaAt V curve tq := by
    intro s hs
    exact Rd.gamma_const hc hm h s hs tq htq
  have hargOrd : ∀ s t, argOrdC (argAt N V curve s) = argOrdC (argAt N V curve t) := by
    intro s t
    funext j
    change (((Fin.append
      (Fin.append (N.factor.ordinary (A.parameter V))
        (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
          (chartAlong P V curve s).2))
      (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ) =
      (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
            (chartAlong P V curve t).2))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ)
    simp only [Fin.append_left]
  have hzeroArg : ∀ s t,
      zeroProfA (argAt N V curve s) = zeroProfA (argAt N V curve t) := by
    intro s t
    have hsLast : (argAt N V curve s) (Fin.last _) = 0 := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
            (chartAlong P V curve s).2))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have htLast : (argAt N V curve t) (Fin.last _) = 0 := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
            (chartAlong P V curve t).2))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    unfold zeroProfA
    rw [hargOrd s t, hsLast, htLast]
  have hpotZero : ∀ s t,
      Rd.pot (zeroProfA (argAt N V curve s)) =
        Rd.pot (zeroProfA (argAt N V curve t)) := by
    intro s t
    rw [hzeroArg s t]
  have hpotPos : ∀ s ∈ Icc start finish,
      0 < (Rd.pot (zeroProfA (argAt N V curve s))).re := by
    intro s hs
    have hw := h.box s hs
    have hw0 := zeroProfA_mem hρ₁ hw
    have heq := Rd.base_eq (argAt N V curve s) hw
    have hd := Rd.diag_near (zeroProfA (argAt N V curve s)) hw0
    have hre : |(diagInput N.factor.field.value N.profiles.statePower
        (zeroProfA (argAt N V curve s))).re - 1| ≤ 1 / 2 := by
      calc
        _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (argAt N V curve s)) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hd
    rw [← heq] at hre
    have : (1 / 2 : ℝ) ≤ (Rd.pot (zeroProfA (argAt N V curve s))).re := by
      have := (abs_le.mp hre).1
      linarith
    linarith
  have hshiftPos : ∀ s ∈ Icc start finish,
      0 < (Rd.shift (argAt N V curve s)).re := by
    intro s hs
    have hn := Rd.shift_near (argAt N V curve s) (h.box s hs)
    have hre : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
      calc
        _ ≤ ‖Rd.shift (argAt N V curve s) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hn
    have := (abs_le.mp hre).1
    linarith
  have hweightRatio : ∀ s, s ∈ Icc start finish → ∀ t, t ∈ Icc start finish →
      Rd.wAt V curve s / Rd.wAt V curve t =
        (T s * (Rd.shift (argAt N V curve s)).re) /
          (T t * (Rd.shift (argAt N V curve t)).re) := by
    intro s hs t ht
    have hA : N.amplitude (A.parameter V) ≠ 0 := by
      simpa [append_castAdd_param] using
        N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve t)))
          (h.region t ht)
    have hBase : (Rd.pot (zeroProfA (argAt N V curve s))).re =
        (Rd.pot (zeroProfA (argAt N V curve t))).re := by rw [hpotZero]
    have hBaseNe : (Rd.pot (zeroProfA (argAt N V curve t))).re ≠ 0 :=
      (hpotPos t ht).ne'
    have hShiftNe : (Rd.shift (argAt N V curve t)).re ≠ 0 := (hshiftPos t ht).ne'
    have hfac : |N.amplitude (A.parameter V)| ≠ 0 := abs_ne_zero.mpr hA
    dsimp [AnnularResidual.wAt, T]
    rw [hBase]
    have hTt : T t ≠ 0 := (P.positive_clock _ (h.region t ht)).ne'
    have hTs : T s ≠ 0 := (P.positive_clock _ (h.region s hs)).ne'
    field_simp [hfac, hBaseNe, hShiftNe, hTt, hTs]
    <;> ring
  have hslotExp : ∀ s ∈ Icc start finish, ∀ j : Fin N.profiles.count,
      Rd.slotAt V curve s j = N.profiles.coefficient j (A.parameter V) *
        Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (T s) +
          (N.profiles.statePower j : ℝ) * Real.log (U s) +
          (N.profiles.clockPower j : ℝ) *
            Real.log (Rd.shift (argAt N V curve s)).re) := by
    intro s hs j
    let argR := mkArg (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (T s) (U s)) 0
    have harg : argAt N V curve s = complexify argR := by
      rfl
    have hbox := h.box s hs
    have hprof : argProfC (argAt N V curve s) j =
        (N.profiles.value (A.parameter V) (T s) (U s) j : ℂ) := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) : ℝ) : ℂ) =
        ((N.profiles.value (A.parameter V) (T s) (U s) j : ℝ) : ℂ)
      simp only [Fin.append_left, Fin.append_right]
    have him := Rd.shift_real argR (by simpa [harg] using hbox)
    have hshiftEq : Rd.shift (argAt N V curve s) =
        (Rd.shift (argAt N V curve s)).re := by
      apply Complex.ext
      · rfl
      · simpa [harg] using him
    have hTpos : 0 < T s := by
      change 0 < (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve s)))).1
      exact P.positive_clock _ (h.region s hs)
    have hUpos : 0 < U s := by
      change 0 < (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve s)))).2
      exact N.positive_state _ (h.region s hs)
    have hshiftPos' : 0 < (Rd.shift (argAt N V curve s)).re := hshiftPos s hs
    have hpow :
        ((Real.rpow (Rd.shift (argAt N V curve s)).re
          (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) =
          (Rd.shift (argAt N V curve s)) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by
      rw [hshiftEq]
      simpa using Complex.ofReal_cpow hshiftPos'.le
        (N.profiles.clockPower j : ℝ)
    have hmain : Rd.slotAt V curve s j =
        (N.profiles.value (A.parameter V) (T s) (U s) j) *
          Real.rpow (Rd.shift (argAt N V curve s)).re
            (N.profiles.clockPower j : ℝ) := by
      unfold AnnularResidual.slotAt
      rw [hprof, ← hpow]
      simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hmain]
    dsimp [ScalarProfiles.value]
    rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hUpos,
      Real.rpow_def_of_pos hshiftPos']
    have hjoin := realExp_mul_three
      (Real.log (T s) * (N.profiles.clockPower j : ℝ))
      (Real.log (U s) * (N.profiles.statePower j : ℝ))
      (Real.log (Rd.shift (argAt N V curve s)).re * (N.profiles.clockPower j : ℝ))
    calc
      _ = N.profiles.coefficient j (A.parameter V) *
          (Real.exp (Real.log (T s) * (N.profiles.clockPower j : ℝ)) *
            Real.exp (Real.log (U s) * (N.profiles.statePower j : ℝ)) *
              Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
                (N.profiles.clockPower j : ℝ))) := by ring
      _ = N.profiles.coefficient j (A.parameter V) *
          Real.exp (Real.log (T s) * (N.profiles.clockPower j : ℝ) +
            Real.log (U s) * (N.profiles.statePower j : ℝ) +
            Real.log (Rd.shift (argAt N V curve s)).re *
              (N.profiles.clockPower j : ℝ)) := by rw [hjoin]
      _ = _ := by congr 2 <;> ring
  have hresidSlot : ∀ s ∈ Icc start finish, ∀ j : Fin N.profiles.count,
      residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
        (argAt N V curve s) (ζ s : ℂ) j =
        ((Rd.slotAt V curve s j *
          Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) : ℝ) : ℂ) := by
    intro s hs j
    let argR := mkArg (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (T s) (U s)) 0
    have harg : argAt N V curve s = complexify argR := rfl
    have hbox := h.box s hs
    have him := Rd.shift_real argR (by simpa [harg] using hbox)
    have hshiftEq : Rd.shift (argAt N V curve s) =
        (Rd.shift (argAt N V curve s)).re := by
      apply Complex.ext
      · rfl
      · simpa [harg] using him
    have hTpos : 0 < T s := by
      change 0 < (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve s)))).1
      exact P.positive_clock _ (h.region s hs)
    have hUpos : 0 < U s := by
      change 0 < (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve s)))).2
      exact N.positive_state _ (h.region s hs)
    have hprof : argProfC (argAt N V curve s) j =
        (N.profiles.value (A.parameter V) (T s) (U s) j : ℂ) := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) : ℝ) : ℂ) =
        ((N.profiles.value (A.parameter V) (T s) (U s) j : ℝ) : ℂ)
      simp only [Fin.append_left, Fin.append_right]
    have hpow : ((Real.rpow (Rd.shift (argAt N V curve s)).re
        (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) =
        (Rd.shift (argAt N V curve s)) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by
      rw [hshiftEq]
      simpa using Complex.ofReal_cpow (hshiftPos s hs).le
        (N.profiles.clockPower j : ℝ)
    have hexp : Complex.exp (-((N.profiles.statePower j : ℚ) : ℂ) * (ζ s : ℂ)) =
        (Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) : ℂ) := by
      have he : -((N.profiles.statePower j : ℚ) : ℂ) * (ζ s : ℂ) =
          ((-(N.profiles.statePower j : ℝ) * ζ s : ℝ) : ℂ) := by push_cast; ring
      rw [he, ← Complex.ofReal_exp]
    have hslotPower : Rd.slotAt V curve s j =
        N.profiles.value (A.parameter V) (T s) (U s) j *
          Real.rpow (Rd.shift (argAt N V curve s)).re
            (N.profiles.clockPower j : ℝ) := by
      rw [hslotExp s hs j]
      dsimp [ScalarProfiles.value]
      rw [Real.rpow_def_of_pos hTpos,
        Real.rpow_def_of_pos hUpos,
        Real.rpow_def_of_pos (hshiftPos s hs)]
      have hjoin := realExp_mul_three
        (Real.log (T s) * (N.profiles.clockPower j : ℝ))
        (Real.log (U s) * (N.profiles.statePower j : ℝ))
        (Real.log (Rd.shift (argAt N V curve s)).re * (N.profiles.clockPower j : ℝ))
      calc
        _ = N.profiles.coefficient j (A.parameter V) *
            Real.exp (Real.log (T s) * (N.profiles.clockPower j : ℝ) +
              Real.log (U s) * (N.profiles.statePower j : ℝ) +
              Real.log (Rd.shift (argAt N V curve s)).re *
                (N.profiles.clockPower j : ℝ)) := by congr 2 <;> ring
        _ = N.profiles.coefficient j (A.parameter V) *
            (Real.exp (Real.log (T s) * (N.profiles.clockPower j : ℝ)) *
              Real.exp (Real.log (U s) * (N.profiles.statePower j : ℝ)) *
                Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
                  (N.profiles.clockPower j : ℝ))) := by rw [hjoin]
        _ = N.profiles.coefficient j (A.parameter V) *
            Real.exp (Real.log (T s) * (N.profiles.clockPower j : ℝ)) *
            Real.exp (Real.log (U s) * (N.profiles.statePower j : ℝ)) *
            Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
              (N.profiles.clockPower j : ℝ)) := by ring
    unfold residSlots
    rw [hprof, ← hpow, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← hslotPower]
  let p := certOuterEndpoint (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount x
  have hδquarter : |δ| < 1 / 4 := by
    exact lt_of_lt_of_le hδ (by linarith)
  have hδq : δ * q = Rd.gammaAt V curve tq / D := by
    dsimp [δ, q, AnnularResidual.deltaAt]
    field_simp [ne_of_gt hq, ne_of_gt (by exact_mod_cast hD0)]
  have hratio_end : (Rd.wAt V curve tp / D) / q =
      Rd.wAt V curve tp / Rd.wAt V curve tq := by
    dsimp [q]
    field_simp [ne_of_gt hq, ne_of_gt hwtp, ne_of_gt (by exact_mod_cast hD0)]
  have houter_action : action q δ (Rd.wAt V curve tp / D) = Q := by
    rw [action, hratio_end, hδq]
    dsimp [Q, AnnularResidual.outerAt]
  have hSpos : 0 < Q - q := by
    have hq0 : 0 < q := hqD
    linarith [hqQ]
  have htime_phys := Hilbert16.TerminalModels.boundedActionTime_physical
    q (δ * q) (Rd.wAt V curve tp / D) (Q - q) hqD
    (le_of_lt (div_lt_div_of_pos_right hlt (by exact_mod_cast hD0)))
    (by rw [mul_div_cancel_right₀ δ hqD.ne']; exact hδquarter)
    hSpos.ne'
  have htime : Hilbert16.TerminalModels.boundedActionTime
      (δ, (Q - q) / q) 1 = (Rd.wAt V curve tp / D) / q := by
    have hnorm : (Hilbert16.TerminalModels.additiveAction q (δ * q)
        (Rd.wAt V curve tp / D) - q) / (Q - q) = 1 := by
      change (action q δ (Rd.wAt V curve tp / D) - q) / (Q - q) = 1
      rw [houter_action]
      exact div_self hSpos.ne'
    rw [hnorm] at htime_phys
    rw [mul_div_cancel_right₀ δ hqD.ne'] at htime_phys
    exact htime_phys
  have hqNonzero : q ≠ 0 := by
    exact ne_of_gt hqD
  have hpEq : p = Rd.wAt V curve tp / D := by
    dsimp [p, certOuterEndpoint]
    rw [hclockx, hactionx, houterx]
    rw [htime]
    field_simp [hqNonzero]
    <;> ring
  have hflow : ∀ s ∈ uIcc tq tp,
      HasDerivAt ζ ((κ * D) * Rfield s * θ' s) s := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hIcc hs)
    let w' := Classical.choose e
    have hAD : w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) =
        |N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
          diagRe N V curve s := (Classical.choose_spec e).2.2
    have hθ' : θ' s = w' / D := by simp [θ', hs, e, w']
    have htrIcc : tr ∈ Icc start finish := by
      rcases htr with rfl | rfl
      · exact htq
      · exact htp
    have hRD := Rd.residual_deriv hc hm h htrIcc s (hIcc hs)
    have hsmall := h.small s (hIcc hs)
    have hCpos : 0 < C := by
      by_contra hC
      have hC' : C ≤ 0 := le_of_not_gt hC
      have hrad : 0 < min ρ₃ (1 / 2) := lt_min hρ₃ (by norm_num)
      have hquot : min ρ₃ (1 / 2) / C ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hrad.le hC'
      linarith [norm_nonneg (argProfC (argAt N V curve s))]
    have hprofbound : ‖argProfC (argAt N V curve s)‖ < ρ₃ / C :=
      lt_of_lt_of_le hsmall
        (div_le_div_of_nonneg_right (min_le_left ρ₃ (1 / 2)) hCpos.le)
    have hstatebound : ‖(ζ s : ℂ)‖ < ρ₃ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hrad : residStateR ρ₁ ρ₃ < ρ₃ := by
        unfold residStateR
        have := min_le_right ρ₁ ρ₃
        linarith
      exact (hz s hs).trans hrad
    have hresidEq := Rd.resid_eq (argAt N V curve s) (h.box s (hIcc hs))
      (ζ s : ℂ) hprofbound hstatebound
    let phys := Fin.append (A.parameter V) (planeCoordinates (curve s))
    let prof := N.profiles.value (A.parameter V) (T s) (U s)
    let argReal := mkArg (N.factor.ordinary (A.parameter V)) prof 0
    let profMask : Space N.profiles.count := fun j =>
      if N.profiles.statePower j = 0 then prof j else 0
    have hregion : phys ∈ P.region := by simpa [phys] using h.region s (hIcc hs)
    have hfactorBall : complexify (N.factor.arguments (A.parameter V) prof 0) ∈
        Metric.ball (cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)))
          N.factor.radius := by
      have hb := (N.bounds phys hregion).2.1
      simpa [phys, prof, T, U, chartAlong, WeakFactor.arguments,
        append_castAdd_param] using hb
    have hfactorBall2 : complexify (N.factor.arguments (A.parameter V) prof 0) ∈
        Metric.ball (cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)))
          (2 * N.factor.radius) :=
      ball_subset_ball (by linarith [N.factor.radius_positive]) hfactorBall
    have hfactorDomain : complexify (N.factor.arguments (A.parameter V) prof 0) ∈
        N.factor.field.domain :=
      N.room phys hregion (by
        simpa [phys, append_castAdd_param] using hfactorBall2)
    have hargsDiff (Y : Space N.profiles.count) :
        complexify (N.factor.arguments (A.parameter V) Y 0) -
            cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)) =
          complexify (Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) Y)
            (fun _ : Fin 1 => (0 : ℝ))) := by
      ext i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun m => ?_) (fun k => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun k => ?_) (fun j => ?_) m
        · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_left, Fin.append_right]
        · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_left, Fin.append_right]
      · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_left, Fin.append_right]
    have hactualNorm : ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
        (fun _ : Fin 1 => (0 : ℝ))‖ < N.factor.radius := by
      have hb := hfactorBall
      rw [Metric.mem_ball, dist_eq_norm] at hb
      rw [hargsDiff prof, norm_complexify] at hb
      exact hb
    have hmaskedNorm :
        ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) profMask)
          (fun _ : Fin 1 => (0 : ℝ))‖ ≤
        ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
          (fun _ : Fin 1 => (0 : ℝ))‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun m => ?_) (fun k => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun k => ?_) (fun j => ?_) m
        · simp [Fin.append_left, Fin.append_right]
        · by_cases hb : N.profiles.statePower j = 0
          · have hcoord := norm_le_pi_norm
              (Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
                (fun _ : Fin 1 => (0 : ℝ)))
              (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
            simpa [profMask, hb, Fin.append_left, Fin.append_right] using hcoord
          · simp [profMask, hb, Fin.append_left, Fin.append_right]
      · simp [Fin.append_left, Fin.append_right]
    have hmaskedBall : complexify (N.factor.arguments (A.parameter V) profMask 0) ∈
        Metric.ball (cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)))
          N.factor.radius := by
      rw [Metric.mem_ball, dist_eq_norm, hargsDiff profMask, norm_complexify]
      exact hmaskedNorm.trans_lt hactualNorm
    have hmaskedBall2 : complexify (N.factor.arguments (A.parameter V) profMask 0) ∈
        Metric.ball (cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)))
          (2 * N.factor.radius) :=
      ball_subset_ball (by linarith [N.factor.radius_positive]) hmaskedBall
    have hmaskedDomain : complexify (N.factor.arguments (A.parameter V) profMask 0) ∈
        N.factor.field.domain :=
      N.room phys hregion (by
        simpa [phys, append_castAdd_param] using hmaskedBall2)
    have hfactorIm : (factorAt N.factor.field.value (argAt N V curve s)).im = 0 := by
      have hfactorArg : mkArgC (argOrdC (argAt N V curve s))
          (argProfC (argAt N V curve s)) 0 =
          complexify (N.factor.arguments (A.parameter V) prof 0) := by
        have hlast : (argAt N V curve s) (Fin.last _) = 0 := by
          change (((Fin.append
            (Fin.append (N.factor.ordinary (A.parameter V))
              (N.profiles.value (A.parameter V) (T s) (U s)))
            (fun _ : Fin 1 => (0 : ℝ)))
              (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
          simp only [Fin.append_right]
          simp
        have hmk := mkArgC_eta (argAt N V curve s)
        rw [hlast] at hmk
        calc
          _ = argAt N V curve s := hmk
          _ = complexify argReal := rfl
          _ = complexify (N.factor.arguments (A.parameter V) prof 0) := rfl
      unfold factorAt
      rw [hfactorArg]
      exact N.factor.field.real_values _ hfactorDomain
    have hmaskedArg : pureMask N.profiles.statePower (argAt N V curve s) =
        complexify (N.factor.arguments (A.parameter V) profMask 0) := by
      have hargR : argAt N V curve s = complexify
          (mkArg (N.factor.ordinary (A.parameter V)) prof 0) := rfl
      rw [hargR, pureMask_complexify]
      congr 1
      funext i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun m => ?_) (fun j => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun k => ?_) (fun j => ?_) m
        · simp [profMask, prof, T, U, chartAlong, WeakFactor.arguments, mkArg, mkArgC,
            pureMask, argOrdC, argProfC, complexify,
            Fin.append_left, Fin.append_right]
        · by_cases hb : N.profiles.statePower j = 0
          · simp [profMask, prof, T, U, chartAlong, WeakFactor.arguments, mkArg, mkArgC,
              pureMask, argOrdC, argProfC, complexify, hb,
              Fin.append_left, Fin.append_right]
          · simp [profMask, prof, T, U, chartAlong, WeakFactor.arguments, mkArg, mkArgC,
              pureMask, argOrdC, argProfC, complexify, hb,
              Fin.append_left, Fin.append_right]
      · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        have hleft :
            (pureMask N.profiles.statePower
              (complexify (mkArg (N.factor.ordinary (A.parameter V)) prof 0))
              (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1))).re = 0 := by
          have hsource : complexify (mkArg (N.factor.ordinary (A.parameter V)) prof 0)
              (Fin.last _) = 0 := by
            change (((Fin.append
              (Fin.append (N.factor.ordinary (A.parameter V)) prof)
              (fun _ : Fin 1 => (0 : ℝ)))
                (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
            simp only [Fin.append_right]
            simp
          change (pureMask N.profiles.statePower
              (complexify (mkArg (N.factor.ordinary (A.parameter V)) prof 0))
              (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1))).re = 0
          unfold pureMask mkArgC
          rw [Fin.append_right]
          rw [hsource]
          simp
        have hright : N.factor.arguments (A.parameter V) profMask 0
            (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) = 0 := by
          simp [WeakFactor.arguments, Fin.append_left, Fin.append_right]
        rw [hleft, hright]
    have hdiagLast : (pureMask N.profiles.statePower (argAt N V curve s)) (Fin.last _) = 0 := by
      rw [hmaskedArg]
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V)) profMask)
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have hdiagIm : (diagInput N.factor.field.value N.profiles.statePower
        (argAt N V curve s)).im = 0 := by
      unfold diagInput factorAt
      have hmk := mkArgC_eta (pureMask N.profiles.statePower (argAt N V curve s))
      rw [hdiagLast] at hmk
      rw [hmk, hmaskedArg]
      exact N.factor.field.real_values _ hmaskedDomain
    let argR := mkArg (N.factor.ordinary (A.parameter V)) prof 0
    let zeroR := mkArg (N.factor.ordinary (A.parameter V)) (0 : Space N.profiles.count) 0
    have hargR : argAt N V curve s = complexify argR := rfl
    have hordR : argOrdC (argAt N V curve s) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      funext j
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ) =
        ((N.factor.ordinary (A.parameter V) j : ℝ) : ℂ)
      simp only [Fin.append_left]
    have hlastR : (argAt N V curve s) (Fin.last _) = 0 := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have hzeroR : zeroProfA (argAt N V curve s) = complexify zeroR := by
      unfold zeroProfA
      rw [hordR, hlastR]
      ext i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun m => ?_) (fun j => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun k => ?_) (fun j => ?_) m
        · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
        · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
      · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
    have hzeroBox := zeroProfA_mem hρ₁ (h.box s (hIcc hs))
    have hzeroBoxR : complexify zeroR ∈ baseBoxC (complexify ω₀) ρ₁ := by
      rw [← hzeroR]
      exact hzeroBox
    have hpotIm0 : (Rd.pot (complexify zeroR)).im = 0 := Rd.pot_real zeroR hzeroBoxR
    have hpotIm : (Rd.pot (zeroProfA (argAt N V curve s))).im = 0 := by
      rw [hzeroR]
      exact hpotIm0
    have hrestIm : (Rd.rest (argAt N V curve s)).im = 0 :=
      Rd.rest_real argR (by simpa [hargR] using h.box s (hIcc hs))
    have hshiftIm : (Rd.shift (argAt N V curve s)).im = 0 :=
      Rd.shift_real argR (by simpa [hargR] using h.box s (hIcc hs))
    have hpotEq : Rd.pot (zeroProfA (argAt N V curve s)) =
        (Rd.pot (zeroProfA (argAt N V curve s))).re :=
      complex_eq_real_of_im_zero hpotIm
    have hrestEq : Rd.rest (argAt N V curve s) =
        (Rd.rest (argAt N V curve s)).re := complex_eq_real_of_im_zero hrestIm
    have hshiftEq : Rd.shift (argAt N V curve s) =
        (Rd.shift (argAt N V curve s)).re := complex_eq_real_of_im_zero hshiftIm
    have hratioEq : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) =
        (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re := by
      apply complex_eq_real_of_im_zero
      change (Rd.rest (argAt N V curve s) /
        (Rd.pot (zeroProfA (argAt N V curve s)) * Rd.shift (argAt N V curve s))).im = 0
      rw [hrestEq, hpotEq, hshiftEq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
      exact Complex.ofReal_im _
    have hfactorEq : factorAt N.factor.field.value (argAt N V curve s) =
        (factorAt N.factor.field.value (argAt N V curve s)).re :=
      complex_eq_real_of_im_zero hfactorIm
    have hdiagEq : diagInput N.factor.field.value N.profiles.statePower
        (argAt N V curve s) =
          (diagInput N.factor.field.value N.profiles.statePower
            (argAt N V curve s)).re := complex_eq_real_of_im_zero hdiagIm
    have hcomplexEq : (1 + ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)) *
        (factorAt N.factor.field.value (argAt N V curve s) /
          diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) - 1) =
        ((1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
          (factorRe N V curve s / diagRe N V curve s - 1) : ℂ) := by
      rw [hratioEq, hfactorEq, hdiagEq]
      simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_one, factorRe, diagRe]
      rfl
    have hReal : Rfield s =
        (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
          (factorRe N V curve s / diagRe N V curve s - 1) ∧
        diagRe N V curve s ≠ 0 := by
      constructor
      · calc
          Rfield s = (Rd.resid.value
              (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
                Rd.shift (argAt N V curve s) (ζ s : ℂ))).re := rfl
          _ = ((1 + ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)) *
              (factorAt N.factor.field.value (argAt N V curve s) /
                diagInput N.factor.field.value N.profiles.statePower
                  (argAt N V curve s) - 1)).re := congrArg Complex.re hresidEq
          _ = _ := by rw [hcomplexEq]; simp
      · have hd := Rd.diag_near (argAt N V curve s) (h.box s (hIcc hs))
        have hre : |(diagInput N.factor.field.value N.profiles.statePower
            (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
          calc
            _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
                (argAt N V curve s) - 1‖ := Complex.abs_re_le_norm _
            _ ≤ 1 / 2 := hd
        have hpos : (1 / 2 : ℝ) ≤ diagRe N V curve s := by
          have := (abs_le.mp hre).1
          simpa [diagRe] using (show (1 / 2 : ℝ) ≤
            (diagInput N.factor.field.value N.profiles.statePower
              (argAt N V curve s)).re by linarith)
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) hpos)
    have hconv : (κ * D) * Rfield s * θ' s =
        ampSign N V * |N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
          (factorRe N V curve s - diagRe N V curve s) := by
      rw [hReal.1, hθ']
      calc
        (κ * D) *
            ((1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
              (factorRe N V curve s / diagRe N V curve s - 1)) * (w' / D) =
            κ * (w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re)) *
              (factorRe N V curve s / diagRe N V curve s - 1) := by
                field_simp [show (D : ℝ) ≠ 0 by
                  exact ne_of_gt (by exact_mod_cast hD0)]
                <;> ring
        _ = κ * (|N.amplitude (A.parameter V)| *
              P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
              diagRe N V curve s) *
              (factorRe N V curve s / diagRe N V curve s - 1) := by rw [hAD]
        _ = ampSign N V * |N.amplitude (A.parameter V)| *
              P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
              (factorRe N V curve s - diagRe N V curve s) := by
                have hκ : κ = ampSign N V := rfl
                rw [hκ]
                field_simp [hReal.2]
                <;> ring
    have hRD' := hRD.congr_deriv hconv.symm
    simpa [ζ] using hRD'
  obtain ⟨hθends, y, hy0, hy1, hyd⟩ := normalized_clock htheta_ne hθderiv hθderiv_ne
    hflow
  have hθspan : θ tp - θ tq = Rd.wAt V curve tp / D - Rd.wAt V curve tq / D := rfl
  have hmodel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ uIcc tq tp,
      (θ s - θ tq) / (θ tp - θ tq) = u → y u = ζ s →
      addBFormula S x u (y u) = (θ tp - θ tq) * ((κ * D) * Rfield s) := by
    intro u hu s hs hratio hyus
    have hθden : θ tp - θ tq ≠ 0 := sub_ne_zero.mpr (Ne.symm hθends)
    have hθmul := (div_eq_iff hθden).mp hratio
    have hθpath : θ s = θ tq + u * (θ tp - θ tq) := by linarith
    have hqθ : q = θ tq := rfl
    have hpθ : p = θ tp := by
      dsimp [p, θ]
      exact hpEq
    have hW : q + u * (p - q) = Rd.wAt V curve s / D := by
      calc
        q + u * (p - q) = θ tq + u * (θ tp - θ tq) := by rw [hqθ, hpθ]
        _ = θ s := hθpath.symm
        _ = Rd.wAt V curve s / D := rfl
    have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hpq : 0 < p - q := by
      rw [hpEq]
      dsimp [q]
      rw [← sub_div]
      exact div_pos (sub_pos.mpr hlt) hDreal
    have hWpos : 0 < q + u * (p - q) := by
      have hu0 : 0 ≤ u := hu.1
      have hmul : 0 ≤ u * (p - q) := mul_nonneg hu0 hpq.le
      linarith [hqD, hmul]
    have hWdivpos : 0 < Rd.wAt V curve s / D := by
      calc
        0 < q + u * (p - q) := hWpos
        _ = Rd.wAt V curve s / D := hW
    have hwspos : 0 < Rd.wAt V curve s := by
      have hmul := mul_pos hWdivpos hDreal
      rwa [div_mul_cancel₀ _ hDreal.ne'] at hmul
    have hratioW : (Rd.wAt V curve s / D) / q =
        Rd.wAt V curve s / Rd.wAt V curve tq := by
      dsimp [q]
      field_simp [ne_of_gt hq, ne_of_gt (by exact_mod_cast hD0)]
    have hInc : D * (action q δ (Rd.wAt V curve s / D) - q) =
        Rd.wAt V curve s - Rd.wAt V curve tq +
          Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) := by
      rw [action, hratioW, hδq]
      dsimp [q]
      field_simp
      <;> ring
    have hIncP : D * (Q - q) =
        Rd.wAt V curve tp - Rd.wAt V curve tq +
          Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq) := by
      calc
        D * (Q - q) = D * (action q δ (Rd.wAt V curve tp / D) - q) := by
          rw [houter_action]
        _ = _ := by
          rw [action, hratio_end, hδq]
          dsimp [q]
          field_simp [ne_of_gt hq, ne_of_gt (by exact_mod_cast hD0)]
          <;> ring
    have htrIcc : tr ∈ Icc start finish := by
      rcases htr with rfl | rfl
      · exact htq
      · exact htp
    have hgammaTr : Rd.gammaAt V curve tr = Rd.gammaAt V curve tq := hgamma tr htrIcc
    have hTspos : 0 < T s := P.positive_clock _ (h.region s (hIcc hs))
    have hTqpos : 0 < T tq := P.positive_clock _ (h.region tq htq)
    have hTppos : 0 < T tp := P.positive_clock _ (h.region tp htp)
    have hUspos : 0 < U s := N.positive_state _ (h.region s (hIcc hs))
    have hUqpos : 0 < U tq := N.positive_state _ (h.region tq htq)
    have hUppos : 0 < U tp := N.positive_state _ (h.region tp htp)
    have hshspos : 0 < (Rd.shift (argAt N V curve s)).re := hshiftPos s (hIcc hs)
    have hshqpos : 0 < (Rd.shift (argAt N V curve tq)).re := hshiftPos tq htq
    have hshppos : 0 < (Rd.shift (argAt N V curve tp)).re := hshiftPos tp htp
    have hlogWq : Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) =
        Real.log (T s) + Real.log (Rd.shift (argAt N V curve s)).re -
          (Real.log (T tq) + Real.log (Rd.shift (argAt N V curve tq)).re) := by
      rw [hweightRatio s (hIcc hs) tq htq]
      rw [Real.log_div (ne_of_gt (mul_pos hTspos hshspos))
        (ne_of_gt (mul_pos hTqpos hshqpos))]
      rw [Real.log_mul hTspos.ne' hshspos.ne', Real.log_mul hTqpos.ne' hshqpos.ne']
      try ring
    have hlogWp : Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) =
        Real.log (T s) + Real.log (Rd.shift (argAt N V curve s)).re -
          (Real.log (T tp) + Real.log (Rd.shift (argAt N V curve tp)).re) := by
      rw [hweightRatio s (hIcc hs) tp htp]
      rw [Real.log_div (ne_of_gt (mul_pos hTspos hshspos))
        (ne_of_gt (mul_pos hTppos hshppos))]
      rw [Real.log_mul hTspos.ne' hshspos.ne', Real.log_mul hTppos.ne' hshppos.ne']
      try ring
    have htrWpos : 0 < Rd.wAt V curve tr := by
      rcases htr with rfl | rfl
      · exact hq
      · exact hwtp
    have hlogtrQ : Real.log (Rd.wAt V curve s / Rd.wAt V curve tr) -
        Real.log (Rd.wAt V curve tq / Rd.wAt V curve tr) =
        Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) := by
      rw [Real.log_div hwspos.ne' htrWpos.ne', Real.log_div hq.ne' htrWpos.ne',
        Real.log_div hwspos.ne' hq.ne']
      ring
    have hlogtrP : Real.log (Rd.wAt V curve s / Rd.wAt V curve tr) -
        Real.log (Rd.wAt V curve tp / Rd.wAt V curve tr) =
        Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) := by
      rw [Real.log_div hwspos.ne' htrWpos.ne', Real.log_div hwtp.ne' htrWpos.ne',
        Real.log_div hwspos.ne' hwtp.ne']
      ring
    have hζdiffQ : ζ s - ζ tq =
        Real.log (U s / U tq) - κ * D * (action q δ (Rd.wAt V curve s / D) - q) := by
      have hraw : ζ s - ζ tq = Real.log (U s) - Real.log (U tq) -
          κ * (Rd.wAt V curve s - Rd.wAt V curve tq +
            Rd.gammaAt V curve tr *
              (Real.log (Rd.wAt V curve s / Rd.wAt V curve tr) -
                Real.log (Rd.wAt V curve tq / Rd.wAt V curve tr))) := by
        unfold ζ AnnularResidual.zAt
        ring
      have hrawQ : ζ s - ζ tq = Real.log (U s) - Real.log (U tq) -
          κ * (Rd.wAt V curve s - Rd.wAt V curve tq +
            Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tq)) := by
        simpa only [hlogtrQ, hgammaTr] using hraw
      calc
        ζ s - ζ tq = Real.log (U s) - Real.log (U tq) -
            κ * (Rd.wAt V curve s - Rd.wAt V curve tq +
              Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tq)) := hrawQ
        _ = Real.log (U s) - Real.log (U tq) -
              κ * (D * (action q δ (Rd.wAt V curve s / D) - q)) := by rw [← hInc]
        _ = Real.log (U s / U tq) - κ * D * (action q δ (Rd.wAt V curve s / D) - q) := by
              rw [Real.log_div hUspos.ne' hUqpos.ne']
              ring
    have hζdiffP : ζ s - ζ tp =
        Real.log (U s / U tp) - κ * D * (action q δ (Rd.wAt V curve s / D) - Q) := by
      have hraw : ζ s - ζ tp = Real.log (U s) - Real.log (U tp) -
          κ * (Rd.wAt V curve s - Rd.wAt V curve tp +
            Rd.gammaAt V curve tr *
              (Real.log (Rd.wAt V curve s / Rd.wAt V curve tr) -
                Real.log (Rd.wAt V curve tp / Rd.wAt V curve tr))) := by
        unfold ζ AnnularResidual.zAt
        ring
      have hIncSP : D * (action q δ (Rd.wAt V curve s / D) - Q) =
          Rd.wAt V curve s - Rd.wAt V curve tp +
            Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) := by
        have hlogsub : Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) -
            Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq) =
            Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) := by
          rw [Real.log_div hwspos.ne' hq.ne', Real.log_div hwtp.ne' hq.ne',
            Real.log_div hwspos.ne' hwtp.ne']
          ring
        calc
          D * (action q δ (Rd.wAt V curve s / D) - Q) =
              D * (action q δ (Rd.wAt V curve s / D) - q) - D * (Q - q) := by ring
          _ = (Rd.wAt V curve s - Rd.wAt V curve tq +
              Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tq)) -
                (Rd.wAt V curve tp - Rd.wAt V curve tq +
                  Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq)) := by
              rw [hInc, hIncP]
          _ = Rd.wAt V curve s - Rd.wAt V curve tp +
              Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) := by
              calc
                _ = Rd.wAt V curve s - Rd.wAt V curve tp +
                    Rd.gammaAt V curve tq *
                      (Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) -
                        Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq)) := by ring
                _ = _ := by rw [hlogsub]
      have hrawP : ζ s - ζ tp = Real.log (U s) - Real.log (U tp) -
          κ * (Rd.wAt V curve s - Rd.wAt V curve tp +
            Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tp)) := by
        simpa only [hlogtrP, hgammaTr] using hraw
      calc
        ζ s - ζ tp = Real.log (U s) - Real.log (U tp) -
            κ * (Rd.wAt V curve s - Rd.wAt V curve tp +
              Rd.gammaAt V curve tq * Real.log (Rd.wAt V curve s / Rd.wAt V curve tp)) := hrawP
        _ = Real.log (U s) - Real.log (U tp) -
              κ * (D * (action q δ (Rd.wAt V curve s / D) - Q)) := by rw [← hIncSP]
        _ = Real.log (U s / U tp) - κ * D * (action q δ (Rd.wAt V curve s / D) - Q) := by
              rw [Real.log_div hUspos.ne' hUppos.ne']
              ring
    have hslotFromq : ∀ j : Fin N.profiles.count,
        Rd.slotAt V curve s j = Rd.slotAt V curve tq j *
          Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tq)
            (N.profiles.clockPower j : ℝ) *
          Real.exp ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq))) := by
      intro j
      have hpowRatio : Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tq)
          (N.profiles.clockPower j : ℝ) =
          Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) *
            (N.profiles.clockPower j : ℝ)) :=
        Real.rpow_def_of_pos (div_pos hwspos hq) (N.profiles.clockPower j : ℝ)
      rw [hslotExp s (hIcc hs) j, hslotExp tq htq j, hpowRatio]
      have hExpArg :
          (N.profiles.clockPower j : ℝ) * Real.log (T s) +
            (N.profiles.statePower j : ℝ) * Real.log (U s) +
            (N.profiles.clockPower j : ℝ) *
              Real.log (Rd.shift (argAt N V curve s)).re =
          ((N.profiles.clockPower j : ℝ) * Real.log (T tq) +
            (N.profiles.statePower j : ℝ) * Real.log (U tq) +
            (N.profiles.clockPower j : ℝ) *
              Real.log (Rd.shift (argAt N V curve tq)).re) +
            Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) *
              (N.profiles.clockPower j : ℝ) +
            (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq)) := by
        rw [hlogWq]
        ring
      have hjoin := realExp_mul_three
        ((N.profiles.clockPower j : ℝ) * Real.log (T tq) +
          (N.profiles.statePower j : ℝ) * Real.log (U tq) +
          (N.profiles.clockPower j : ℝ) *
            Real.log (Rd.shift (argAt N V curve tq)).re)
        (Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) *
          (N.profiles.clockPower j : ℝ))
        ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq)))
      calc
        _ = N.profiles.coefficient j (A.parameter V) *
            Real.exp (((N.profiles.clockPower j : ℝ) * Real.log (T tq) +
              (N.profiles.statePower j : ℝ) * Real.log (U tq) +
              (N.profiles.clockPower j : ℝ) *
                Real.log (Rd.shift (argAt N V curve tq)).re) +
              Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) *
                (N.profiles.clockPower j : ℝ) +
              (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq))) := by
                rw [hExpArg]
        _ = N.profiles.coefficient j (A.parameter V) *
            (Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (T tq) +
                (N.profiles.statePower j : ℝ) * Real.log (U tq) +
                (N.profiles.clockPower j : ℝ) *
                  Real.log (Rd.shift (argAt N V curve tq)).re) *
              Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve tq) *
                (N.profiles.clockPower j : ℝ)) *
              Real.exp ((N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tq)))) := by rw [hjoin]
        _ = _ := by ring
    have hslotFromp : ∀ j : Fin N.profiles.count,
        Rd.slotAt V curve s j = Rd.slotAt V curve tp j *
          Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tp)
            (N.profiles.clockPower j : ℝ) *
          Real.exp ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp))) := by
      intro j
      have hpowRatio : Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tp)
          (N.profiles.clockPower j : ℝ) =
          Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) *
            (N.profiles.clockPower j : ℝ)) :=
        Real.rpow_def_of_pos (div_pos hwspos hwtp) (N.profiles.clockPower j : ℝ)
      rw [hslotExp s (hIcc hs) j, hslotExp tp htp j, hpowRatio]
      have hExpArg :
          (N.profiles.clockPower j : ℝ) * Real.log (T s) +
            (N.profiles.statePower j : ℝ) * Real.log (U s) +
            (N.profiles.clockPower j : ℝ) *
              Real.log (Rd.shift (argAt N V curve s)).re =
          ((N.profiles.clockPower j : ℝ) * Real.log (T tp) +
            (N.profiles.statePower j : ℝ) * Real.log (U tp) +
            (N.profiles.clockPower j : ℝ) *
              Real.log (Rd.shift (argAt N V curve tp)).re) +
            Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) *
              (N.profiles.clockPower j : ℝ) +
            (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp)) := by
        rw [hlogWp]
        ring
      have hjoin := realExp_mul_three
        ((N.profiles.clockPower j : ℝ) * Real.log (T tp) +
          (N.profiles.statePower j : ℝ) * Real.log (U tp) +
          (N.profiles.clockPower j : ℝ) *
            Real.log (Rd.shift (argAt N V curve tp)).re)
        (Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) *
          (N.profiles.clockPower j : ℝ))
        ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp)))
      calc
        _ = N.profiles.coefficient j (A.parameter V) *
            Real.exp (((N.profiles.clockPower j : ℝ) * Real.log (T tp) +
              (N.profiles.statePower j : ℝ) * Real.log (U tp) +
              (N.profiles.clockPower j : ℝ) *
                Real.log (Rd.shift (argAt N V curve tp)).re) +
              Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) *
                (N.profiles.clockPower j : ℝ) +
              (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp))) := by
                rw [hExpArg]
        _ = N.profiles.coefficient j (A.parameter V) *
            (Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (T tp) +
                (N.profiles.statePower j : ℝ) * Real.log (U tp) +
                (N.profiles.clockPower j : ℝ) *
                  Real.log (Rd.shift (argAt N V curve tp)).re) *
              Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve tp) *
                (N.profiles.clockPower j : ℝ)) *
              Real.exp ((N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tp)))) := by rw [hjoin]
        _ = _ := by ring
    let W : ℝ := Rd.wAt V curve s / D
    let χ : Space S.slow.count := Rd.slowAmpAt D V curve tq tp
    have hWq : W / q = Rd.wAt V curve s / Rd.wAt V curve tq := by
      dsimp [W]
      exact hratioW
    have hWp : W / p = Rd.wAt V curve s / Rd.wAt V curve tp := by
      dsimp [W]
      rw [hpEq]
      field_simp
    have hWpos' : 0 < W := div_pos hwspos (by exact_mod_cast hD0)
    have hpPos : 0 < p := by rw [hpEq]; exact hpD
    have hQpos : 0 < Q := lt_trans (by positivity : (0 : ℝ) < 4 * q) hqQ
    have hpowprod : ∀ a : ℝ,
        Real.rpow (Q / p) a * Real.rpow (W / Q) a = Real.rpow (W / p) a := by
      intro a
      have hmul : Real.rpow ((Q / p) * (W / Q)) a =
          Real.rpow (Q / p) a * Real.rpow (W / Q) a :=
        Real.mul_rpow (div_nonneg hQpos.le hpPos.le) (div_nonneg hWpos'.le hQpos.le)
      calc
        Real.rpow (Q / p) a * Real.rpow (W / Q) a =
            Real.rpow ((Q / p) * (W / Q)) a := hmul.symm
        _ = Real.rpow (W / p) a := by
          congr 1
          field_simp [hQpos.ne', hpPos.ne']
          <;> ring
    have hslowPure : ∀ j : Fin N.profiles.count, N.profiles.statePower j = 0 →
        slowProfiles S.slow q Q W χ (Fin.castSucc j) = Rd.slotAt V curve s j := by
      intro j hbzero
      have hExp : S.slow.exponent (Fin.castSucc j) = N.profiles.clockPower j := by
        dsimp [S, residualSpec, residSlow]
        simp [hbzero]
      by_cases hneg : N.profiles.clockPower j < 0
      · have hχ : χ (Fin.castSucc j) = Rd.slotAt V curve tq j := by
          simp [χ, AnnularResidual.slowAmpAt, hbzero, hneg]
        have hslot := hslotFromq j
        rw [hbzero, Rat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hslot
        unfold slowProfiles
        rw [hExp, hχ]
        simp only [if_pos hneg]
        rw [hWq]
        exact hslot.symm
      · have hχ : χ (Fin.castSucc j) =
            Rd.slotAt V curve tp j * Rd.outerPow D V curve tq tp j := by
          simp [χ, AnnularResidual.slowAmpAt, hbzero, hneg]
        have hslot := hslotFromp j
        rw [hbzero, Rat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hslot
        have houterPow : Rd.outerPow D V curve tq tp j =
            Real.rpow (Q / p) (N.profiles.clockPower j : ℝ) := by
          simp [AnnularResidual.outerPow, Q, p, hpEq]
        unfold slowProfiles
        rw [hExp, hχ]
        simp only [if_neg hneg]
        rw [houterPow]
        calc
          Rd.slotAt V curve tp j * Real.rpow (Q / p) (N.profiles.clockPower j : ℝ) *
              Real.rpow (W / Q) (N.profiles.clockPower j : ℝ) =
              Rd.slotAt V curve tp j *
                (Real.rpow (Q / p) (N.profiles.clockPower j : ℝ) *
                  Real.rpow (W / Q) (N.profiles.clockPower j : ℝ)) := by ring
          _ = Rd.slotAt V curve tp j * Real.rpow (W / p) (N.profiles.clockPower j : ℝ) := by
              rw [hpowprod]
          _ = Rd.slotAt V curve tp j *
                Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tp)
                  (N.profiles.clockPower j : ℝ) := by rw [hWp]
          _ = Rd.slotAt V curve s j := hslot.symm
    let E := Rd.leftAmpAt κ V curve tq tr
    let H := Rd.rightAmpAt κ D V curve tq tp tr
    have hκcases : κ = 1 ∨ κ = -1 := by
      dsimp [κ, ampSign]
      split_ifs <;> simp
    have hfastSide : ∀ j : Fin N.profiles.count,
        N.profiles.statePower j ≠ 0 →
          leftSide κ N.profiles.statePower j ∨ rightSide κ N.profiles.statePower j := by
      intro j hb
      have hbR : (N.profiles.statePower j : ℝ) ≠ 0 := by exact_mod_cast hb
      rcases hκcases with hk | hk
      · rw [hk]
        rcases lt_or_gt_of_ne hbR with hn | hp
        · exact Or.inl (by simpa [leftSide] using hn)
        · exact Or.inr (by simpa [rightSide] using hp)
      · rw [hk]
        rcases lt_or_gt_of_ne hbR with hn | hp
        · right
          unfold rightSide
          nlinarith
        · left
          unfold leftSide
          nlinarith
    have hcharge : ∀ j : Fin N.profiles.count, N.profiles.statePower j ≠ 0 →
        (chargeOf D (N.profiles.statePower j) : ℝ) =
          (D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
      intro j hb
      exact residCharge_eq D (N.profiles.statePower j) hD0 hb (hD j)
    have hleftProfile : ∀ j : Fin N.profiles.count,
        leftSide κ N.profiles.statePower j →
        additiveLeftProfiles (residCharges (leftSide κ N.profiles.statePower)
          N.profiles.statePower D) N.profiles.clockPower q δ W E j =
            Rd.slotAt V curve s j *
              Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
      intro j hleft
      have hb : N.profiles.statePower j ≠ 0 := by
        intro hb
        simp [leftSide, hb] at hleft
      have hweight :
          ((residCharges (leftSide κ N.profiles.statePower) N.profiles.statePower D).weight j : ℝ) =
            (D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
        change ((if leftSide κ N.profiles.statePower j then
          chargeOf D (N.profiles.statePower j) else 1 : ℕ) : ℝ) = _
        rw [if_pos hleft]
        exact hcharge j hb
      have hκb : (N.profiles.statePower j : ℝ) * κ * D =
          -((residCharges (leftSide κ N.profiles.statePower)
            N.profiles.statePower D).weight j : ℝ) := by
        rcases hκcases with hk | hk
        · have hneg : (N.profiles.statePower j : ℝ) < 0 := by
            simpa [leftSide, hk] using hleft
          calc
            (N.profiles.statePower j : ℝ) * κ * D =
                (N.profiles.statePower j : ℝ) * 1 * D := by rw [hk]
            _ = -(D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
                rw [abs_of_neg hneg]
                ring
            _ = -((residCharges (leftSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) := by rw [hweight]; ring
        · have hneg : -((N.profiles.statePower j : ℝ)) < 0 := by
            simpa [leftSide, hk] using hleft
          have hpos : 0 < (N.profiles.statePower j : ℝ) := by linarith
          calc
            (N.profiles.statePower j : ℝ) * κ * D =
                (N.profiles.statePower j : ℝ) * (-1) * D := by rw [hk]
            _ = -(D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
                rw [abs_of_pos hpos]
                ring
            _ = -((residCharges (leftSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) := by rw [hweight]; ring
      have hEvalue : E j = Rd.slotAt V curve tq j *
          Real.exp (-(N.profiles.statePower j : ℝ) * ζ tq) := by
        simp [E, AnnularResidual.leftAmpAt, hleft, ζ]
      have hlogstate : Real.log (U s) - Real.log (U tq) - ζ s =
          -ζ tq + κ * D * (action q δ W - q) := by
        have h := hζdiffQ
        rw [Real.log_div hUspos.ne' hUqpos.ne'] at h
        linarith
      have hExpArg :
          -(N.profiles.statePower j : ℝ) * ζ tq +
              -(((residCharges (leftSide κ N.profiles.statePower)
                N.profiles.statePower D).weight j : ℝ) * (action q δ W - q)) =
            (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq)) +
              -((N.profiles.statePower j : ℝ) * ζ s) := by
        calc
          _ = -(N.profiles.statePower j : ℝ) * ζ tq +
                (-((residCharges (leftSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ)) * (action q δ W - q) := by ring
          _ = -(N.profiles.statePower j : ℝ) * ζ tq +
                ((N.profiles.statePower j : ℝ) * κ * D) * (action q δ W - q) := by
                  rw [hκb.symm]
          _ = (N.profiles.statePower j : ℝ) *
                (-ζ tq + κ * D * (action q δ W - q)) := by ring
          _ = (N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tq) - ζ s) := by rw [← hlogstate]
          _ = (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq)) +
                -((N.profiles.statePower j : ℝ) * ζ s) := by ring
      have hexp : Real.exp (-(N.profiles.statePower j : ℝ) * ζ tq) *
          Real.exp (-((residCharges (leftSide κ N.profiles.statePower)
            N.profiles.statePower D).weight j : ℝ) * (action q δ W - q)) =
          Real.exp ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tq))) *
            Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
        rw [← Real.exp_add, ← Real.exp_add]
        convert congrArg Real.exp hExpArg using 1 <;> ring
      unfold additiveLeftProfiles
      rw [hEvalue, hweight, hWq, hslotFromq j]
      calc
        _ = Rd.slotAt V curve tq j *
              Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tq)
                (N.profiles.clockPower j : ℝ) *
              (Real.exp (-(N.profiles.statePower j : ℝ) * ζ tq) *
              Real.exp (-((residCharges (leftSide κ N.profiles.statePower)
                N.profiles.statePower D).weight j : ℝ) * (action q δ W - q))) := by
          rw [hweight]
          ring
        _ = Rd.slotAt V curve tq j *
              Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tq)
                (N.profiles.clockPower j : ℝ) *
              (Real.exp ((N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tq))) *
                Real.exp (-(N.profiles.statePower j : ℝ) * ζ s)) := by rw [hexp]
        _ = _ := by ring
    have hrightProfile : ∀ j : Fin N.profiles.count,
        rightSide κ N.profiles.statePower j →
        additiveRightProfiles (residCharges (rightSide κ N.profiles.statePower)
          N.profiles.statePower D) N.profiles.clockPower q Q δ W H j =
            Rd.slotAt V curve s j *
              Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
      intro j hright
      have hb : N.profiles.statePower j ≠ 0 := by
        intro hb
        simp [rightSide, hb] at hright
      have hweight :
          ((residCharges (rightSide κ N.profiles.statePower) N.profiles.statePower D).weight j : ℝ) =
            (D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
        change ((if rightSide κ N.profiles.statePower j then
          chargeOf D (N.profiles.statePower j) else 1 : ℕ) : ℝ) = _
        rw [if_pos hright]
        exact hcharge j hb
      have hκb : (N.profiles.statePower j : ℝ) * κ * D =
          (residCharges (rightSide κ N.profiles.statePower)
            N.profiles.statePower D).weight j := by
        rcases hκcases with hk | hk
        · have hpos : 0 < (N.profiles.statePower j : ℝ) := by
            simpa [rightSide, hk] using hright
          calc
            (N.profiles.statePower j : ℝ) * κ * D =
                (N.profiles.statePower j : ℝ) * 1 * D := by rw [hk]
            _ = (D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
                rw [abs_of_pos hpos]
                ring
            _ = (residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j := by rw [hweight]
        · have hpos : 0 < (-1 : ℝ) * (N.profiles.statePower j : ℝ) := by
            simpa [rightSide, hk] using hright
          have hneg : (N.profiles.statePower j : ℝ) < 0 := by linarith
          calc
            (N.profiles.statePower j : ℝ) * κ * D =
                (N.profiles.statePower j : ℝ) * (-1) * D := by rw [hk]
            _ = (D : ℝ) * |(N.profiles.statePower j : ℝ)| := by
                rw [abs_of_neg hneg]
                ring
            _ = (residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j := by rw [hweight]
      have hHvalue : H j = Rd.slotAt V curve tp j *
          Real.exp (-(N.profiles.statePower j : ℝ) * ζ tp) *
            Rd.outerPow D V curve tq tp j := by
        simp [H, AnnularResidual.rightAmpAt, hright, ζ]
      have hOuterPow : Rd.outerPow D V curve tq tp j =
          Real.rpow (Q / p) (N.profiles.clockPower j : ℝ) := by
        simp [AnnularResidual.outerPow, Q, p, hpEq]
      have hlogstate : Real.log (U s) - Real.log (U tp) - ζ s =
          -ζ tp + κ * D * (action q δ W - Q) := by
        have h := hζdiffP
        rw [Real.log_div hUspos.ne' hUppos.ne'] at h
        linarith
      have hExpArg :
          -(N.profiles.statePower j : ℝ) * ζ tp +
              -(((residCharges (rightSide κ N.profiles.statePower)
                N.profiles.statePower D).weight j : ℝ) * (Q - action q δ W)) =
            (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp)) +
              -((N.profiles.statePower j : ℝ) * ζ s) := by
        calc
          _ = -(N.profiles.statePower j : ℝ) * ζ tp +
                ((residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) * (action q δ W - Q) := by ring
          _ = -(N.profiles.statePower j : ℝ) * ζ tp +
                ((N.profiles.statePower j : ℝ) * κ * D) * (action q δ W - Q) := by
                  rw [hκb]
          _ = (N.profiles.statePower j : ℝ) *
                (-ζ tp + κ * D * (action q δ W - Q)) := by ring
          _ = (N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tp) - ζ s) := by rw [← hlogstate]
          _ = (N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp)) +
                -((N.profiles.statePower j : ℝ) * ζ s) := by ring
      have hexp : Real.exp (-(N.profiles.statePower j : ℝ) * ζ tp) *
          Real.exp (-((residCharges (rightSide κ N.profiles.statePower)
            N.profiles.statePower D).weight j : ℝ) * (Q - action q δ W)) =
          Real.exp ((N.profiles.statePower j : ℝ) * (Real.log (U s) - Real.log (U tp))) *
            Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
        rw [← Real.exp_add, ← Real.exp_add]
        convert congrArg Real.exp hExpArg using 1 <;> ring
      unfold additiveRightProfiles
      rw [hHvalue, hOuterPow, hslotFromp j]
      calc
        _ = Rd.slotAt V curve tp j *
              (Real.rpow (Q / p) (N.profiles.clockPower j : ℝ) *
                Real.rpow (W / Q) (N.profiles.clockPower j : ℝ)) *
              (Real.exp (-(N.profiles.statePower j : ℝ) * ζ tp) *
                Real.exp (-((residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) * (Q - action q δ W))) := by ring
        _ = Rd.slotAt V curve tp j * Real.rpow (W / p) (N.profiles.clockPower j : ℝ) *
              (Real.exp (-(N.profiles.statePower j : ℝ) * ζ tp) *
                Real.exp (-((residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) * (Q - action q δ W))) := by
              rw [hpowprod]
        _ = Rd.slotAt V curve tp j *
              Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tp)
                (N.profiles.clockPower j : ℝ) *
              (Real.exp (-(N.profiles.statePower j : ℝ) * ζ tp) *
                Real.exp (-((residCharges (rightSide κ N.profiles.statePower)
                  N.profiles.statePower D).weight j : ℝ) * (Q - action q δ W))) := by rw [hWp]
        _ = Rd.slotAt V curve tp j *
              Real.rpow (Rd.wAt V curve s / Rd.wAt V curve tp)
                (N.profiles.clockPower j : ℝ) *
              (Real.exp ((N.profiles.statePower j : ℝ) *
                (Real.log (U s) - Real.log (U tp))) *
                Real.exp (-(N.profiles.statePower j : ℝ) * ζ s)) := by rw [hexp]
        _ = _ := by ring
    have hslowLay : laySlow (N.profiles.count + 1) N.profiles.count
        N.profiles.count N.factor.ordinaryCount x = Rd.slowAmpAt D V curve tq tp := by
      rw [← additiveLayout_slow, htuple]
    have hleftLay : layLeft (N.profiles.count + 1) N.profiles.count
        N.profiles.count N.factor.ordinaryCount x = Rd.leftAmpAt κ V curve tq tr := by
      rw [← additiveLayout_left, htuple]
    have hrightLay : layRight (N.profiles.count + 1) N.profiles.count
        N.profiles.count N.factor.ordinaryCount x = Rd.rightAmpAt κ D V curve tq tp tr := by
      rw [← additiveLayout_right, htuple]
    have hparamLay : layParam (N.profiles.count + 1) N.profiles.count
        N.profiles.count N.factor.ordinaryCount x = N.factor.ordinary (A.parameter V) := by
      rw [← additiveLayout_param, htuple]
    let X : Space S.slow.count := slowProfiles S.slow q Q W χ
    let Ev : Space S.left.count :=
      additiveLeftProfiles S.left S.leftPower q δ W E
    let Hv : Space S.right.count :=
      additiveRightProfiles S.right S.rightPower q Q δ W H
    let η : Space S.ordinaryDimension := N.factor.ordinary (A.parameter V)
    let Xc : Space (N.profiles.count + 1) := X
    let Evc : Space N.profiles.count := Ev
    let Hvc : Space N.profiles.count := Hv
    let ηc : Space N.factor.ordinaryCount := η
    let modelArg : Space ((N.profiles.count + 1) + N.profiles.count + N.profiles.count + 1 +
        N.factor.ordinaryCount) :=
      Fin.append (Fin.append (Fin.append (Fin.append Xc Evc) Hvc)
        (fun _ : Fin 1 => y u)) ηc
    have hargOrdAt : argOrdC (argAt N V curve s) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      funext j
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ) =
        ((N.factor.ordinary (A.parameter V) j : ℝ) : ℂ)
      simp only [Fin.append_left]
    let argR := mkArg (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (T s) (U s)) 0
    let zeroR := mkArg (N.factor.ordinary (A.parameter V))
      (0 : Space N.profiles.count) 0
    have hargR : argAt N V curve s = complexify argR := rfl
    have hlastR : (argAt N V curve s) (Fin.last _) = 0 := by
      change (((Fin.append
        (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (T s) (U s)))
        (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have hzeroR : zeroProfA (argAt N V curve s) = complexify zeroR := by
      unfold zeroProfA
      rw [hargOrdAt, hlastR]
      ext i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun m => ?_) (fun j => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun k => ?_) (fun j => ?_) m
        · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
        · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
      · simp [zeroR, mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
    have hboxArg := h.box s (hIcc hs)
    have hzeroBox := zeroProfA_mem hρ₁ hboxArg
    have hzeroBoxR : complexify zeroR ∈ baseBoxC (complexify ω₀) ρ₁ := by
      rw [← hzeroR]
      exact hzeroBox
    have hpotIm : (Rd.pot (zeroProfA (argAt N V curve s))).im = 0 := by
      rw [hzeroR]
      exact Rd.pot_real zeroR hzeroBoxR
    have hrestIm : (Rd.rest (argAt N V curve s)).im = 0 :=
      Rd.rest_real argR (by simpa [hargR] using hboxArg)
    have hshiftIm : (Rd.shift (argAt N V curve s)).im = 0 :=
      Rd.shift_real argR (by simpa [hargR] using hboxArg)
    have hpotEq : Rd.pot (zeroProfA (argAt N V curve s)) =
        (Rd.pot (zeroProfA (argAt N V curve s))).re :=
      complex_eq_real_of_im_zero hpotIm
    have hrestEq : Rd.rest (argAt N V curve s) =
        (Rd.rest (argAt N V curve s)).re := complex_eq_real_of_im_zero hrestIm
    have hshiftEq : Rd.shift (argAt N V curve s) =
        (Rd.shift (argAt N V curve s)).re := complex_eq_real_of_im_zero hshiftIm
    have hratioEq : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) =
        (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re := by
      apply complex_eq_real_of_im_zero
      change (Rd.rest (argAt N V curve s) /
        (Rd.pot (zeroProfA (argAt N V curve s)) * Rd.shift (argAt N V curve s))).im = 0
      rw [hrestEq, hpotEq, hshiftEq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
      exact Complex.ofReal_im _
    have hA0 : N.amplitude (A.parameter V) ≠ 0 := by
      simpa [append_castAdd_param] using
        N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve s)))
          (h.region s (hIcc hs))
    have hTspos : 0 < T s := P.positive_clock _ (h.region s (hIcc hs))
    have hratioRe : (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re =
        Rd.gammaAt V curve s / Rd.wAt V curve s := by
      change (Rd.rest (argAt N V curve s) /
        (Rd.pot (zeroProfA (argAt N V curve s)) * Rd.shift (argAt N V curve s))).re = _
      rw [hrestEq, hpotEq, hshiftEq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
      simp only [Complex.ofReal_re]
      change (Rd.rest (argAt N V curve s)).re /
          ((Rd.pot (zeroProfA (argAt N V curve s))).re *
            (Rd.shift (argAt N V curve s)).re) =
        (|N.amplitude (A.parameter V)| * (chartAlong P V curve s).1 *
          (Rd.rest (argAt N V curve s)).re) /
          (|N.amplitude (A.parameter V)| * (chartAlong P V curve s).1 *
            (Rd.pot (zeroProfA (argAt N V curve s))).re *
              (Rd.shift (argAt N V curve s)).re)
      field_simp [abs_ne_zero.mpr hA0, hTspos.ne', (hpotPos s (hIcc hs)).ne',
        (hshiftPos s (hIcc hs)).ne']
      <;> exact (mul_div_cancel_right₀ (Rd.rest (argAt N V curve s)).re hTspos.ne').symm
    have hratioA : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) =
        (Rd.gammaAt V curve s : ℂ) / (Rd.wAt V curve s : ℂ) := by
      calc
        _ = ((ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re : ℂ) := hratioEq
        _ = ((Rd.gammaAt V curve s / Rd.wAt V curve s : ℝ) : ℂ) :=
          congrArg (fun z : ℝ => (z : ℂ)) hratioRe
        _ = (Rd.gammaAt V curve s : ℂ) / (Rd.wAt V curve s : ℂ) := by
          rw [Complex.ofReal_div]
    have hχlast : χ (Fin.last N.profiles.count) =
        Rd.gammaAt V curve tq / Rd.wAt V curve tq := by
      simp [χ, AnnularResidual.slowAmpAt, AnnularResidual.deltaAt]
    have hslowExpLast : S.slow.exponent (Fin.last N.profiles.count) = -1 := by
      simp [S, residualSpec, residSlow]
    have hXlast : X (Fin.last N.profiles.count) =
        Rd.gammaAt V curve s / Rd.wAt V curve s := by
      dsimp [X, slowProfiles]
      rw [hχlast, hslowExpLast]
      simp only [Rat.cast_neg, Rat.cast_one, if_pos (by norm_num : (-1 : ℚ) < 0),
        Real.rpow_neg_one]
      rw [hWq, ← hgamma s (hIcc hs)]
      field_simp [hwspos.ne', hq.ne']
      <;> ring
    have hslots : bSlots N.profiles.statePower
        (bAppend (complexify Xc) (complexify Evc) (complexify Hvc) (y u : ℂ)
          (complexify ηc)) =
        Fin.snoc (residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
          (argAt N V curve s) (ζ s : ℂ))
          (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [bSlots, Fin.snoc_last, bX_append]
        calc
          (complexify X) (Fin.last N.profiles.count) =
              ((X (Fin.last N.profiles.count) : ℝ) : ℂ) := rfl
          _ = ((Rd.gammaAt V curve s / Rd.wAt V curve s : ℝ) : ℂ) :=
              congrArg (fun z : ℝ => (z : ℂ)) hXlast
          _ = (Rd.gammaAt V curve s : ℂ) / (Rd.wAt V curve s : ℂ) := by
              rw [Complex.ofReal_div]
          _ = ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) := hratioA.symm
      · simp only [bSlots, Fin.snoc_castSucc, bX_append, bE_append, bH_append]
        by_cases hbzero : N.profiles.statePower j = 0
        · simp only [if_pos hbzero]
          have hslow := hslowPure j hbzero
          have hslowC : ((X (Fin.castSucc j) : ℝ) : ℂ) =
              ((Rd.slotAt V curve s j : ℝ) : ℂ) :=
            congrArg (fun z : ℝ => (z : ℂ)) (by simpa [X, hslowLay] using hslow)
          change ((X (Fin.castSucc j) : ℝ) : ℂ) =
            residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
              (argAt N V curve s) (ζ s : ℂ) j
          rw [hslowC]
          have hres := hresidSlot s (hIcc hs) j
          simpa [residSlots, hbzero] using hres.symm
        · rcases hfastSide j hbzero with hleft | hright
          · have hrightNot : ¬ rightSide κ N.profiles.statePower j := by
              intro hright
              have hleft' := hleft
              unfold leftSide at hleft'
              unfold rightSide at hright
              linarith
            have hE := hleftProfile j hleft
            have hHzero : Hv j = 0 := by
              simp [Hv, H, S, residualSpec, hrightLay, additiveRightProfiles,
                AnnularResidual.rightAmpAt, hrightNot]
            simp only [if_neg hbzero]
            have hEModel : Ev j = Rd.slotAt V curve s j *
                Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
              change additiveLeftProfiles
                (residCharges (leftSide κ N.profiles.statePower) N.profiles.statePower D)
                N.profiles.clockPower q δ W E j = _
              exact hE
            change ((Ev j : ℝ) : ℂ) + ((Hv j : ℝ) : ℂ) =
              residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
                (argAt N V curve s) (ζ s : ℂ) j
            rw [hEModel, hHzero]
            have hres := hresidSlot s (hIcc hs) j
            simpa [residSlots] using hres.symm
          · have hleftNot : ¬ leftSide κ N.profiles.statePower j := by
              intro hleft
              have hright' := hright
              unfold rightSide at hright'
              unfold leftSide at hleft
              linarith
            have hH := hrightProfile j hright
            have hEzero : Ev j = 0 := by
              simp [Ev, E, S, residualSpec, hleftLay, additiveLeftProfiles,
                AnnularResidual.leftAmpAt, hleftNot]
            simp only [if_neg hbzero]
            have hHModel : Hv j = Rd.slotAt V curve s j *
                Real.exp (-(N.profiles.statePower j : ℝ) * ζ s) := by
              change additiveRightProfiles
                (residCharges (rightSide κ N.profiles.statePower) N.profiles.statePower D)
                N.profiles.clockPower q Q δ W H j = _
              exact hH
            change ((Ev j : ℝ) : ℂ) + ((Hv j : ℝ) : ℂ) =
              residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
                (argAt N V curve s) (ζ s : ℂ) j
            rw [hEzero, hHModel]
            have hres := hresidSlot s (hIcc hs) j
            simpa [residSlots] using hres.symm
    have hargB : bMap N.profiles.statePower (complexify modelArg) =
        residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest Rd.shift
          (argAt N V curve s) (ζ s : ℂ) := by
      have hargComplex : complexify modelArg =
          bAppend (complexify Xc) (complexify Evc) (complexify Hvc) (y u : ℂ)
            (complexify ηc) := by
        simp only [modelArg, bAppend]
        rw [complexify_finAppend, complexify_finAppend,
          complexify_finAppend, complexify_finAppend]
        rfl
      calc
        bMap N.profiles.statePower (complexify modelArg) =
            bMap N.profiles.statePower
              (bAppend (complexify Xc) (complexify Evc) (complexify Hvc) (y u : ℂ)
                (complexify ηc)) := congrArg (bMap N.profiles.statePower) hargComplex
        _ = residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest Rd.shift
              (argAt N V curve s) (ζ s : ℂ) := by
              simp only [bMap, bEta_append, bZ_append, hslots, ηc]
              change mkArgC (complexify (N.factor.ordinary (A.parameter V)))
                (Fin.snoc (residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
                  (argAt N V curve s) (ζ s : ℂ))
                  (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s))) (y u : ℂ) =
                mkArgC (argOrdC (argAt N V curve s))
                  (Fin.snoc (residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
                    (argAt N V curve s) (ζ s : ℂ))
                    (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s))) (ζ s : ℂ)
              rw [hargOrdAt, hyus]
    have hfield : S.field.realValue modelArg = (κ * D) * Rfield s := by
      change (Hilbert16.BoxKernels.fieldComap Rd.resid (bMapL N.profiles.statePower)
        (bMap_real N.profiles.statePower) (κ * D)).realValue modelArg = _
      simp only [BoundedAnalyticField.realValue, Hilbert16.BoxKernels.fieldComap]
      have hargBL : bMapL N.profiles.statePower (fun j => (modelArg j : ℂ)) =
          residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest Rd.shift
            (argAt N V curve s) (ζ s : ℂ) := by
        calc
          bMapL N.profiles.statePower (fun j => (modelArg j : ℂ)) =
              bMapL N.profiles.statePower (complexify modelArg) := rfl
          _ = bMap N.profiles.statePower (complexify modelArg) := bMapL_apply _ _
          _ = residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest Rd.shift
                (argAt N V curve s) (ζ s : ℂ) := hargB
      rw [hargBL]
      simp [Rfield, Complex.re_ofReal_mul]
    have hfactor : p - q = θ tp - θ tq := by rw [hpθ, hqθ]
    have hclockS : layClock S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = q := by
      simpa [S, residualSpec, residSlow, residCharges] using hclockx
    have houterS : layOuter S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = Q := by
      simpa [S, residualSpec, residSlow, residCharges] using houterx
    have hactionS : layAction S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = δ := by
      simpa [S, residualSpec, residSlow, residCharges] using hactionx
    have hslowS : laySlow S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = Rd.slowAmpAt D V curve tq tp := by
      simpa [S, residualSpec, residSlow, residCharges] using hslowLay
    have hleftS : layLeft S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = Rd.leftAmpAt κ V curve tq tr := by
      simpa [S, residualSpec, residSlow, residCharges] using hleftLay
    have hrightS : layRight S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = Rd.rightAmpAt κ D V curve tq tp tr := by
      simpa [S, residualSpec, residSlow, residCharges] using hrightLay
    have hparamS : layParam S.slow.count S.left.count S.right.count
        S.ordinaryDimension x = N.factor.ordinary (A.parameter V) := by
      simpa [S, residualSpec, residSlow, residCharges] using hparamLay
    have hformula : addBFormula S x u (y u) = (p - q) * S.field.realValue modelArg := by
      have hpS : certOuterEndpoint S.slow.count S.left.count S.right.count
          S.ordinaryDimension x = p := rfl
      simp only [addBFormula, hclockS, houterS, hactionS, hslowS, hleftS,
        hrightS, hparamS, hpS, hW]
      <;> rfl
    calc
      addBFormula S x u (y u) = (p - q) * S.field.realValue modelArg := hformula
      _ = (θ tp - θ tq) * ((κ * D) * Rfield s) := by rw [hfactor, hfield]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · simpa [ζ] using hy0
  · simpa [ζ] using hy1
  · intro u hu
    obtain ⟨s, hs, hratio, hyus, hyderiv⟩ := hyd u hu
    have hderiv := hyderiv.congr_deriv (hmodel u hu s hs hratio hyus).symm
    simpa [S, x, κ, θ, ζ] using hderiv
  · intro u hu
    obtain ⟨s, hs, hratio, hyus, hyderiv⟩ := hyd u hu
    rw [hyus]
    exact hz s hs

end Hilbert16.PowerAnnuli
