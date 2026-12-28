import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
/-!
# Smoothness of the coupled pieces

The undifferentiated jet of a coupled piece is continuously differentiable on
its band room.
Source: 03-separation.tex:270–294; 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The broad band room is open; only the continuity of its boundary curves
and the fixed sign convention enter. -/
private theorem roomDomain_isOpen {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    (j : Fin m) : IsOpen (G.room sign j).domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt ((G.room sign j).continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight ((G.room sign j).continuous_upper.comp Complex.continuous_re)))

/-- The complex exponential is once continuously differentiable over the
reals, with the differential a multiple of the identity. -/
private theorem cexp_hasFDerivAt (x : ℂ) :
    HasFDerivAt Complex.exp (Complex.exp x • (1 : ℂ →L[ℂ] ℂ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hzne : ‖Complex.exp x‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero x)
  have hpos : 0 < ‖Complex.exp x‖ := norm_pos_iff.mpr (Complex.exp_ne_zero x)
  have hkey : ∀ᶠ z in nhds 0, ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := by
    filter_upwards [(Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))] with z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    simpa using Complex.exp_bound_sq (0 : ℂ) z hz1
  have hcr : 0 < c / ‖Complex.exp x‖ := div_pos hc hpos
  have hsmall : Metric.ball (0 : ℂ) (c / ‖Complex.exp x‖) ∈ nhds 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hcr)
  filter_upwards [hkey, hsmall] with z hz2 hz3
  have hz3' : ‖z‖ < c / ‖Complex.exp x‖ := mem_ball_zero_iff.mp hz3
  have hle : ‖Complex.exp x‖ * ‖z‖ ≤ c := by
    have hstep : ‖Complex.exp x‖ * ‖z‖ < ‖Complex.exp x‖ * (c / ‖Complex.exp x‖) :=
      mul_lt_mul_of_pos_left hz3' hpos
    rw [mul_div_cancel₀ _ hzne] at hstep
    exact hstep.le
  show ‖Complex.exp (x + z) - Complex.exp x - Complex.exp x * z‖ ≤ c * ‖z‖
  have hrewrite : Complex.exp (x + z) - Complex.exp x - Complex.exp x * z =
      Complex.exp x * (Complex.exp z - 1 - z) := by
    rw [Complex.exp_add]
    ring
  rw [hrewrite, norm_mul]
  calc ‖Complex.exp x‖ * ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp x‖ * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hz2 (norm_nonneg _)
    _ = (‖Complex.exp x‖ * ‖z‖) * ‖z‖ := by ring
    _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)

/-- The complex exponential is a real `C^1` map. -/
private theorem cexp_contDiff : ContDiff ℝ 1 Complex.exp := by
  have hℂ : ContDiff ℂ 1 Complex.exp :=
    contDiff_one_iff_hasFDerivAt.mpr
      ⟨fun x => Complex.exp x • (1 : ℂ →L[ℂ] ℂ), Complex.continuous_exp.smul continuous_const,
        cexp_hasFDerivAt⟩
  exact hℂ.restrict_scalars ℝ

/-- The packet input is real `C^1` wherever both the ordinary value and the
free logarithms are defined. -/
private theorem packetInput_contDiffAt {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    ContDiffAt ℝ 1 T.input z := by
  rw [contDiffAt_pi]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · have h : ContDiffAt ℝ 1 (fun w => T.ordinary.value w a) z :=
      ((analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => by
      simp [PacketTest.input, Fin.append_left]))
  · have hg : ContDiffAt ℝ 1 (fun w => T.path.freeLog w c) z :=
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).restrictScalars (𝕜 := ℝ)).contDiffAt
    have h : ContDiffAt ℝ 1 (fun w => Complex.exp (T.path.freeLog w c)) z :=
      (cexp_contDiff.contDiffAt (x := T.path.freeLog z c)).comp z hg
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => by
      simp [PacketTest.input, Fin.append_right]))

/-- No coordinate functions and no inner independent derivatives: the formula
evaluates through the field operations and exponentials alone. -/
private def SmoothPiece : PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => False
  | .atom _ => True
  | .add f g => SmoothPiece f ∧ SmoothPiece g
  | .mul f g => SmoothPiece f ∧ SmoothPiece g
  | .inv f => SmoothPiece f
  | .exp f => SmoothPiece f
  | .differentiate _ _ => False

private theorem smoothPiece_sum {l : List (PacketFormula C)}
    (h : ∀ f ∈ l, SmoothPiece f) : SmoothPiece (PacketFormula.sum l) := by
  induction l with
  | nil => exact trivial
  | cons f l ih =>
      exact ⟨h f (by simp), ih fun g hg => h g (by simp [hg])⟩

private theorem smoothPiece_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    SmoothPiece (PacketFormula.normalization (C := C) sign j ν) := by
  have hsum : SmoothPiece (PacketFormula.sum (C := C) (List.ofFn (fun i : Fin m =>
      PacketFormula.mul (C := C) (.constant ((ν i : ℂ)))
        (.exp (.atom (PacketAtom.logarithm (C := C) sign j i)))))) := by
    refine smoothPiece_sum ?_
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨trivial, trivial⟩
  exact hsum

/-- A coupled formula evaluates through field operations and exponentials. -/
private theorem smoothPiece_coupledFormula (sign : Bool) (j p : Fin m) (ell : Space m) :
    SmoothPiece (coupledFormula (C := C) sign j p ell) :=
  ⟨trivial, smoothPiece_normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0)⟩

/-- A smooth-piece formula of `C^1` atoms is `C^1` where it is regular. -/
private theorem smoothPiece_contDiffOn (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (f : PacketFormula C) (hf : SmoothPiece f)
    (hv : ∀ a ∈ f.atoms, ContDiffOn ℝ 1 (v a) W)
    (hreg : ∀ x ∈ W, f.RegularAt v x) :
    ContDiffOn ℝ 1 (f.eval v) W := by
  induction f with
  | constant c => exact contDiffOn_const
  | coordinate j => exact (hf : False).elim
  | atom a => exact hv a (by simp [PacketFormula.atoms])
  | add f g hf' hg' =>
      exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha))
        (fun x hx => (hreg x hx).1)).add
        (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha))
          (fun x hx => (hreg x hx).2))
  | mul f g hf' hg' =>
      exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha))
        (fun x hx => (hreg x hx).1)).mul
        (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha))
          (fun x hx => (hreg x hx).2))
  | inv f hf' =>
      exact (hf' hf hv (fun x hx => (hreg x hx).1)).inv (fun x hx => (hreg x hx).2)
  | exp f hf' => exact cexp_contDiff.comp_contDiffOn (hf' hf hv hreg)
  | differentiate slot f hf' => exact (hf : False).elim

/-- A smooth-piece formula depends on its atom values pointwise. -/
private theorem smoothPiece_eval_congr (v w : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (hf : SmoothPiece f) (x : ComplexSpace (n + k))
    (h : ∀ a ∈ f.atoms, v a x = w a x) : f.eval v x = f.eval w x := by
  induction f with
  | constant c => rfl
  | coordinate j => exact (hf : False).elim
  | atom a => exact h a (by simp [PacketFormula.atoms])
  | add f g hf' hg' =>
      simp only [PacketFormula.eval,
        hf' hf.1 (fun a ha => h a (List.mem_append_left _ ha)),
        hg' hf.2 (fun a ha => h a (List.mem_append_right _ ha))]
  | mul f g hf' hg' =>
      simp only [PacketFormula.eval,
        hf' hf.1 (fun a ha => h a (List.mem_append_left _ ha)),
        hg' hf.2 (fun a ha => h a (List.mem_append_right _ ha))]
  | inv f hf' => simp only [PacketFormula.eval, hf' hf h]
  | exp f hf' => simp only [PacketFormula.eval, hf' hf h]
  | differentiate slot f hf' => exact (hf : False).elim

theorem coupledPiece_jet_contDiffOn (E : PacketEvaluation C T) (sign : Bool) (j p : Fin m)
    (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign j p ell) (T.geometry.room sign j).domain) :
    ContDiffOn ℝ 1 (V.jet []) (T.geometry.room sign j).domain := by
  have hopen : IsOpen (T.geometry.room sign j).domain := roomDomain_isOpen T.geometry sign j
  have hord : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ T.ordinary.domain :=
    fun z hz => (T.room_ordinary_range hz).1
  have hpath : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ T.path.domain :=
    fun z hz => T.geometry.path_domain sign j hz
  rw [hopen.contDiffOn_iff]
  intro z hz
  obtain ⟨W, v, hWopen, hzinW, hrep, hreg, -⟩ := V.local_formula z hz
  have hv1 : ∀ a ∈ (coupledFormula sign j p ell).atoms, ContDiffOn ℝ 1 (v a) W := by
    intro a ha
    obtain ⟨r, -, hWr, heqr⟩ := hrep a ha
    exact (((a.function.smooth r).of_le (by simp)).mono hWr).congr heqr
  have hfv : ContDiffOn ℝ 1 ((coupledFormula sign j p ell).eval v) W :=
    smoothPiece_contDiffOn v _ (smoothPiece_coupledFormula sign j p ell) hv1 hreg
  have hcomp : ContDiffAt ℝ 1 (fun w => (coupledFormula sign j p ell).eval v (T.input w)) z :=
    (hfv.contDiffAt (hWopen.mem_nhds hzinW)).comp z
      (packetInput_contDiffAt (hord z hz) (hpath z hz))
  have hinC : ContinuousAt T.input z :=
    (packetInput_contDiffAt (hord z hz) (hpath z hz)).continuousAt
  refine hcomp.congr_of_eventuallyEq ?_
  unfold Filter.EventuallyEq
  filter_upwards [Filter.inter_mem (hopen.mem_nhds hz)
    (hinC.preimage_mem_nhds (hWopen.mem_nhds hzinW))] with w hw
  obtain ⟨W', v', hW'open, hzinW', hrep', -, hjet'⟩ := V.local_formula w hw.1
  have hxW : T.input w ∈ W := hw.2
  have hxW' : T.input w ∈ W' := hzinW'
  have hagree : (coupledFormula sign j p ell).eval v (T.input w) =
      (coupledFormula sign j p ell).eval v' (T.input w) := by
    refine smoothPiece_eval_congr v v' _ (smoothPiece_coupledFormula sign j p ell)
      (T.input w) ?_
    intro a ha
    obtain ⟨r, htag, hWr, heqr⟩ := hrep a ha
    obtain ⟨r', htag', hWr', heqr'⟩ := hrep' a ha
    calc v a (T.input w) = a.function.value r (T.input w) := heqr hxW
      _ = a.function.value r' (T.input w) :=
          a.function.overlap r r' (htag.trans htag'.symm) ⟨hWr hxW, hWr' hxW'⟩
      _ = v' a (T.input w) := (heqr' hxW').symm
  show V.jet [] w = (coupledFormula sign j p ell).eval v (T.input w)
  rw [hjet' [], hagree]
  rfl

end Hilbert16.Separation
