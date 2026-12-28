import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CoupledPacket
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.SeamExtension
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-!
# Sources of a glued value from its parts, with their constants

The weighted piece sources and the join sources of the seams are sources of the glued value; the
weights lie in `[0, 1]`, so every source keeps its precision, prefactor and cost comparison, and
their number is at most the number of parts.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem roomDomain_isOpen {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (sign : Bool) (j : Fin m) : IsOpen (T.geometry.room sign j).domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt ((T.geometry.room sign j).continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight ((T.geometry.room sign j).continuous_upper.comp Complex.continuous_re)))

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

private theorem cexp_contDiff : ContDiff ℝ 1 Complex.exp := by
  have hℂ : ContDiff ℂ 1 Complex.exp :=
    contDiff_one_iff_hasFDerivAt.mpr
      ⟨fun x => Complex.exp x • (1 : ℂ →L[ℂ] ℂ), Complex.continuous_exp.smul continuous_const,
        cexp_hasFDerivAt⟩
  exact hℂ.restrict_scalars ℝ

private theorem packetInput_contDiffAt {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {z : ℂ} (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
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
    (h : ∀ f ∈ l, SmoothPiece (C := C) f) : SmoothPiece (C := C) (PacketFormula.sum l) := by
  induction l with
  | nil => exact trivial
  | cons f l ih =>
      exact ⟨h f (by simp), ih fun g hg => h g (by simp [hg])⟩

private theorem smoothPiece_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    SmoothPiece (C := C) (PacketFormula.normalization (C := C) sign j ν) := by
  have hsum : SmoothPiece (C := C) (PacketFormula.sum (C := C) (List.ofFn (fun i : Fin m =>
      PacketFormula.mul (C := C) (.constant ((ν i : ℂ)))
        (.exp (.atom (PacketAtom.logarithm (C := C) sign j i)))))) := by
    refine smoothPiece_sum ?_
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨trivial, trivial⟩
  exact hsum

private theorem smoothPiece_coupledFormula (sign : Bool) (j p : Fin m) (ell : Space m) :
    SmoothPiece (C := C) (coupledFormula (C := C) sign j p ell) :=
  ⟨trivial, smoothPiece_normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0)⟩

private theorem smoothPiece_contDiffOn (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (f : PacketFormula C) (hf : SmoothPiece (C := C) f)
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

private theorem smoothPiece_eval_congr (v w : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (hf : SmoothPiece (C := C) f) (x : ComplexSpace (n + k))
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

private theorem coupledPiece_jet_contDiffOn {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign j p ell) (T.geometry.room sign j).domain) :
    ContDiffOn ℝ 1 (V.jet []) (T.geometry.room sign j).domain := by
  have hopen : IsOpen (T.geometry.room sign j).domain := roomDomain_isOpen sign j
  have hord : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ T.ordinary.domain :=
    fun z hz => (T.room_ordinary_range hz).1
  have hpath : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ T.path.domain :=
    fun z hz => T.geometry.path_domain sign j hz
  rw [hopen.contDiffOn_iff]
  intro z hz
  obtain ⟨W, v, hWopen, hzinW, hrep, hreg, -⟩ := V.local_formula z hz
  have hv1 : ∀ a ∈ (coupledFormula (C := C) sign j p ell).atoms, ContDiffOn ℝ 1 (v a) W := by
    intro a ha
    obtain ⟨r, -, hWr, heqr⟩ := hrep a ha
    exact (((a.function.smooth r).of_le (by simp)).mono hWr).congr heqr
  have hfv : ContDiffOn ℝ 1 ((coupledFormula (C := C) sign j p ell).eval v) W :=
    smoothPiece_contDiffOn v _ (smoothPiece_coupledFormula sign j p ell) hv1 hreg
  have hcomp : ContDiffAt ℝ 1 (fun w => (coupledFormula (C := C) sign j p ell).eval v (T.input w)) z :=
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
  have hagree : (coupledFormula (C := C) sign j p ell).eval v (T.input w) =
      (coupledFormula (C := C) sign j p ell).eval v' (T.input w) := by
    refine smoothPiece_eval_congr v v' _ (smoothPiece_coupledFormula sign j p ell)
      (T.input w) ?_
    intro a ha
    obtain ⟨r, htag, hWr, heqr⟩ := hrep a ha
    obtain ⟨r', htag', hWr', heqr'⟩ := hrep' a ha
    calc v a (T.input w) = a.function.value r (T.input w) := heqr hxW
      _ = a.function.value r' (T.input w) :=
          a.function.overlap r r' (htag.trans htag'.symm) ⟨hWr hxW, hWr' hxW'⟩
      _ = v' a (T.input w) := (heqr' hxW').symm
  show V.jet [] w = (coupledFormula (C := C) sign j p ell).eval v (T.input w)
  rw [hjet' [], hagree]
  rfl

/-- The gluing weight of band `j` at level `p`.
It is the product of the extended cutoffs: 1 on the closed piece `j`,
`1 - χ_j` on collar `j`, `χ_{j-1}` on collar `j-1`, and 0 elsewhere.
Source: 03-separation.tex:270–294. -/
private def bandWeight {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m}
    (σ : StateSeams T H p) (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℂ) : ℂ :=
  (if hj0 : 0 < j.val then
    σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
  else 1) *
  (if hjp : j < p then
    1 - σ.extended sign j hjp z
  else 1)

private theorem seam_extended_mem_Icc {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    σ.extended sign j hj z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  simp only [StateSeams.extended]
  split_ifs with h1 h2
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge h1) (lt_of_not_ge h2)
    exact (σ.rule sign j hj).real_range z hcollar

private theorem norm_seam_extended_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖σ.extended sign j hj z‖ ≤ 1 := by
  obtain ⟨r, ⟨h0, h1⟩, heq⟩ := seam_extended_mem_Icc σ sign hj hstart
  rw [← heq, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

private theorem norm_one_sub_seam_extended_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖1 - σ.extended sign j hj z‖ ≤ 1 := by
  obtain ⟨r, ⟨h0, h1⟩, heq⟩ := seam_extended_mem_Icc σ sign hj hstart
  rw [← heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

private theorem norm_bandWeight_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    (j : Fin m) (hj : j ≤ p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖bandWeight σ sign j hj z‖ ≤ 1 := by
  unfold bandWeight
  have h1 : ‖if hj0 : 0 < j.val then
      σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
    else 1‖ ≤ 1 := by
    split_ifs with hj0
    · exact norm_seam_extended_le_one σ sign _ hstart
    · simp
  have h2 : ‖if hjp : j < p then
      1 - σ.extended sign j hjp z
    else 1‖ ≤ 1 := by
    split_ifs with hjp
    · exact norm_one_sub_seam_extended_le_one σ sign hjp hstart
    · simp
  have hA0 : 0 ≤ ‖if hj0 : 0 < j.val then
      σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
    else 1‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖if hjp : j < p then
      1 - σ.extended sign j hjp z
    else 1‖ := norm_nonneg _
  rw [norm_mul]
  nlinarith

private theorem bandWeight_stops_at_join {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j : Fin m} (hj : j ≤ p) (hjp : j < p) {z : ℂ} (hs : (T.geometry.room sign j).start < z.re)
    (hval : bandWeight σ sign j hj z ≠ 0) :
    signedHeight sign z < (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re := by
  by_contra hgt
  have hle : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := le_of_not_gt hgt
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  have hext : σ.extended sign j hjp z = 1 := by
    simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_left hle]
  unfold bandWeight at hval
  simp only [hjp, dite_true, hext, sub_self, mul_zero, ne_eq, not_true_eq_false] at hval

private theorem seam_collar_lower_mono {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign j).collar_positive u hs
    linarith

private theorem seam_collar_upper_mono {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u + (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign l).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign l).collar_positive u hs
    linarith

private theorem seam_extended_on_closed_piece {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j₀ : Fin m} {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p)
    {k : Fin m} (hk : k < p) :
    σ.extended sign k hk z = if k.val < j₀.val then 1 else 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign k).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign k).collar_positive z.re hs
  by_cases hlt : k.val < j₀.val
  · have hj0pos : 0 < j₀.val := by omega
    let prev : Fin m := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
    have hspre : k ≤ prev := by change k.val ≤ j₀.val - 1; omega
    have hmono := seam_collar_upper_mono T.geometry sign hstart hspre
    have hbound := hz.2.1 hj0pos
    have hle : (T.geometry.room sign k).good z.re + (T.geometry.room sign k).collarWidth z.re ≤
        signedHeight sign z := hmono.trans hbound
    have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := by linarith
    simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_left hle, ite_eq_left hlt]
  · have hge : j₀ ≤ k := le_of_not_gt hlt
    have hbound := hz.2.2 (hge.trans_lt hk)
    have hmono := seam_collar_lower_mono T.geometry sign hstart hge
    have hle : signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := hbound.trans hmono
    simp only [StateSeams.extended, ite_eq_left hle, ite_eq_right hlt]

private theorem bandWeight_on_closed_piece {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j₀ : Fin m} (_hj₀ : j₀ ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p)
    (j : Fin m) (hj : j ≤ p) :
    bandWeight σ sign j hj z = if j = j₀ then 1 else 0 := by
  unfold bandWeight
  have hext := fun {k : Fin m} (hk : k < p) => seam_extended_on_closed_piece σ sign hz hk
  by_cases heq : j = j₀
  · have hval : j.val = j₀.val := congr_arg Fin.val heq
    have h1 : (if hj0 : 0 < j.val then
        σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
      else 1) = 1 := by
      split_ifs with hj0
      · rw [hext]
        have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          dsimp; omega
        simp only [this, ite_true]
      · rfl
    have h2 : (if hjp : j < p then
        1 - σ.extended sign j hjp z
      else 1) = 1 := by
      split_ifs with hjp
      · rw [hext]
        have : ¬(j.val < j₀.val) := by omega
        simp only [this, ite_false, sub_zero]
      · rfl
    have h_rhs : (if j = j₀ then (1 : ℂ) else 0) = 1 := by
      simp only [heq, ite_true]
    rw [h_rhs, h1, h2, one_mul]
  · have h_rhs : (if j = j₀ then (1 : ℂ) else 0) = 0 := by
      simp only [heq, ite_false]
    rw [h_rhs]
    have hval_ne : j.val ≠ j₀.val := fun h => heq (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hjp : j < p := (show j.val < j₀.val from hlt).trans_le _hj₀
      have h2 : 1 - σ.extended sign j hjp z = 0 := by
        rw [hext]
        simp only [hlt, ite_true, sub_self]
      rw [dif_pos hjp, h2, mul_zero]
    · have hj0 : 0 < j.val := by omega
      have hprev_lt : j.val - 1 < p.val := by change j.val ≤ p.val at hj; omega
      let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have h1 : σ.extended sign prev hprev_lt z = 0 := by
        rw [hext]
        have : ¬(prev.val < j₀.val) := by dsimp [prev]; omega
        simp only [this, ite_false]
      rw [dif_pos hj0]
      change σ.extended sign prev hprev_lt z * _ = 0
      rw [h1, zero_mul]

private theorem seam_extended_on_collar {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j₀ : Fin m} (hj₀ : j₀ < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar)
    {k : Fin m} (hk : k < p) :
    σ.extended sign k hk z =
      if k.val < j₀.val then 1
      else if k = j₀ then (σ.rule sign j₀ hj₀).value z
      else 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign k).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign k).collar_positive z.re hs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_cases hlt : k.val < j₀.val
  · have hsep := collar_edges_separated T.geometry sign hstart (show k < j₀ from hlt)
    have hle : (T.geometry.room sign k).good z.re + (T.geometry.room sign k).collarWidth z.re ≤
        signedHeight sign z := by linarith
    have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := by linarith
    simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_left hle, ite_eq_left hlt]
  · by_cases heq : k = j₀
    · subst heq
      have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
          (T.geometry.room sign k).collarWidth z.re := by linarith
      have hright : ¬(T.geometry.room sign k).good z.re +
          (T.geometry.room sign k).collarWidth z.re ≤ signedHeight sign z := by linarith
      have hext_val : σ.extended sign k hk z = (σ.rule sign k hk).value z := by
        simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_right hright]
      have h_rhs : (if k.val < k.val then 1
          else if k = k then (σ.rule sign k hk).value z else 0) =
          (σ.rule sign k hk).value z := by
        simp only [lt_self_iff_false, ite_false, ite_true]
      rw [hext_val, h_rhs]
    · have hgt : j₀ < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hsep := collar_edges_separated T.geometry sign hstart hgt
      have hle : signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
          (T.geometry.room sign k).collarWidth z.re := by linarith
      simp only [StateSeams.extended, ite_eq_left hle, ite_eq_right hlt, ite_eq_right heq]

private theorem bandWeight_on_collar {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H : RateThreshold m} {p : Fin m} (σ : StateSeams T H p) (sign : Bool)
    {j₀ : Fin m} (hj₀ : j₀ < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar)
    (j : Fin m) (hj : j ≤ p) :
    bandWeight σ sign j hj z =
      if j = j₀ then 1 - (σ.rule sign j₀ hj₀).value z
      else if j.val = j₀.val + 1 then (σ.rule sign j₀ hj₀).value z
      else 0 := by
  unfold bandWeight
  have hext := fun {k : Fin m} (hk : k < p) => seam_extended_on_collar σ sign hj₀ hz hk
  by_cases heq : j = j₀
  · have hval : j.val = j₀.val := congr_arg Fin.val heq
    have h1 : (if hj0 : 0 < j.val then
        σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
      else 1) = 1 := by
      split_ifs with hj0
      · rw [hext]
        have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          dsimp; omega
        simp only [this, ite_true]
      · rfl
    have h2 : (if hjp : j < p then
        1 - σ.extended sign j hjp z
      else 1) = 1 - (σ.rule sign j₀ hj₀).value z := by
      split_ifs with hjp
      · rw [hext]
        simp only [heq, lt_self_iff_false, ite_false, ite_true]
      · have : j < p := heq.symm ▸ hj₀
        exact (hjp this).elim
    have h_rhs : (if j = j₀ then 1 - (σ.rule sign j₀ hj₀).value z
        else if j.val = j₀.val + 1 then (σ.rule sign j₀ hj₀).value z else 0) =
        1 - (σ.rule sign j₀ hj₀).value z := by
      simp only [heq, ite_true]
    rw [h_rhs, h1, h2, one_mul]
  · by_cases heq1 : j.val = j₀.val + 1
    · have hj0 : 0 < j.val := by omega
      have h1 : σ.extended sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z =
          (σ.rule sign j₀ hj₀).value z := by
        have hext0 := hext (k := ⟨j.val - 1, by have := j.isLt; omega⟩) (by change j.val - 1 < p.val; omega)
        have hval_eq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val = j₀.val := by
          dsimp; omega
        have hnot_lt : ¬(⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          omega
        have his_eq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m) = j₀ := Fin.ext hval_eq
        rw [hext0]
        simp only [hnot_lt, ite_false, his_eq, ite_true]
      have h2 : (if hjp : j < p then
          1 - σ.extended sign j hjp z
        else 1) = 1 := by
        split_ifs with hjp
        · rw [hext]
          have h1_lt : ¬(j.val < j₀.val) := by omega
          have h2_eq : j ≠ j₀ := heq
          simp only [h1_lt, ite_false, h2_eq, sub_zero]
        · rfl
      have h_rhs : (if j = j₀ then 1 - (σ.rule sign j₀ hj₀).value z
          else if j.val = j₀.val + 1 then (σ.rule sign j₀ hj₀).value z else 0) =
          (σ.rule sign j₀ hj₀).value z := by
        simp only [heq, ite_false, heq1, ite_true]
      rw [h_rhs, dif_pos hj0, h1, h2, mul_one]
    · have h_rhs : (if j = j₀ then 1 - (σ.rule sign j₀ hj₀).value z
          else if j.val = j₀.val + 1 then (σ.rule sign j₀ hj₀).value z else 0) = 0 := by
        simp only [heq, ite_false, heq1]
      rw [h_rhs]
      have hval_ne : j.val ≠ j₀.val := fun h => heq (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hjp : j < p := (show j.val < j₀.val from hlt).trans hj₀
        have h2 : 1 - σ.extended sign j hjp z = 0 := by
          rw [hext]
          simp only [hlt, ite_true, sub_self]
        rw [dif_pos hjp, h2, mul_zero]
      · have hgt1 : j₀.val + 1 < j.val := by omega
        have hj0 : 0 < j.val := by omega
        have hprev_lt : j.val - 1 < p.val := by change j.val ≤ p.val at hj; omega
        let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
        have h1 : σ.extended sign prev hprev_lt z = 0 := by
          rw [hext]
          have hprev_ge : ¬(prev.val < j₀.val) := by dsimp [prev]; omega
          have hprev_ne : prev ≠ j₀ := by
            intro h
            apply heq1
            have := congr_arg Fin.val h
            dsimp [prev] at this
            omega
          simp only [hprev_ge, ite_false, hprev_ne]
        rw [dif_pos hj0]
        change σ.extended sign prev hprev_lt z * _ = 0
        rw [h1, zero_mul]

private theorem join_source_stops_at_join {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool} {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    (j : Fin m) (hj : j < p) (_hnext_lt : ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ < p)
    {z : ℂ} (hval : (Q j hj).source.value z ≠ 0) :
    signedHeight sign z < (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).good z.re +
      (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).collarWidth z.re := by
  have hsupp := (Q j hj).source.support
  have hmech := (Q j hj).mechanism
  unfold SourceMechanism.region at hsupp
  rw [hmech] at hsupp
  dsimp only at hsupp
  have hz : z ∈ (T.geometry.room sign j).collar := hsupp (Function.mem_support.mpr hval)
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs' : (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).start < z.re := by
    rwa [T.geometry.common_start]
  have hw' := (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).collar_positive z.re hs'
  have hsep := collar_edges_separated T.geometry sign hstart
    (show j < (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) from by
      change j.val < j.val + 1; omega)
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  linarith

private theorem join_source_val_zero_of_ne {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool} {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    {j₀ j : Fin m} (_hj₀ : j₀ < p) (hj : j < p) (hne : j ≠ j₀)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar) :
    (Q j hj).source.value z = 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hnot : z ∉ (T.geometry.room sign j).collar := by
    intro hjc
    obtain ⟨hjlow, hjhigh⟩ := abs_lt.mp hjc.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := collar_edges_separated T.geometry sign hstart hlt
      linarith
    · have hsep := collar_edges_separated T.geometry sign hstart hgt
      linarith
  have hsupp := (Q j hj).source.support
  have hmech := (Q j hj).mechanism
  unfold SourceMechanism.region at hsupp
  rw [hmech] at hsupp
  dsimp only at hsupp
  by_contra hnz
  exact hnot (hsupp (Function.mem_support.mpr hnz))

private theorem join_source_val_zero_on_closed_piece {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool} {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    {j₀ : Fin m} (_hj₀ : j₀ ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p)
    (j : Fin m) (hj : j < p) :
    (Q j hj).source.value z = 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hnot : z ∉ (T.geometry.room sign j).collar := by
    intro hjc
    obtain ⟨hjlow, hjhigh⟩ := abs_lt.mp hjc.2
    by_cases hlt : j < j₀
    · have hj0pos : 0 < j₀.val := by have := hlt; omega
      let prev : Fin m := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
      have hspre : j ≤ prev := by change j.val ≤ j₀.val - 1; have := hlt; omega
      have hmono := seam_collar_upper_mono T.geometry sign hstart hspre
      have hbound := hz.2.1 hj0pos
      linarith
    · have hge : j₀ ≤ j := le_of_not_gt hlt
      have hbound := hz.2.2 (hge.trans_lt hj)
      have hmono := seam_collar_lower_mono T.geometry sign hstart hge
      linarith
  have hsupp := (Q j hj).source.support
  have hmech := (Q j hj).mechanism
  unfold SourceMechanism.region at hsupp
  rw [hmech] at hsupp
  dsimp only at hsupp
  by_contra hnz
  exact hnot (hsupp (Function.mem_support.mpr hnz))

private def weightedSource {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (w : ℂ → ℂ)
    (hw_le : ∀ z, T.geometry.commonStart < z.re → ‖w z‖ ≤ 1) :
    PacketSource E sign j H where
  mechanism := s.mechanism
  value := fun z => w z * s.value z
  support := by
    intro z hz
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact s.support (Function.mem_support.mpr hnz)
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := by
    intro z hz hready hval
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hval
      simp [hzero]
    exact s.cost_comparison z hz hready hnz
  cost_positive := by
    intro z hz hready hval
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hval
      simp [hzero]
    exact s.cost_positive z hz hready hnz
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := by
    intro z hz hready
    have hstart : T.geometry.commonStart < z.re := by
      simpa only [T.geometry.common_start] using hz.1
    have hw := hw_le z hstart
    have hs := s.estimate z hz hready
    rw [norm_mul]
    calc ‖w z‖ * ‖s.value z‖ ≤ 1 * ‖s.value z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = ‖s.value z‖ := one_mul _
    _ ≤ s.prefactor * Real.exp (-s.precision * s.cost z) := hs

private theorem weightedSource_sourceWithin {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (w : ℂ → ℂ)
    (hw_le : ∀ z, T.geometry.commonStart < z.re → ‖w z‖ ≤ 1) {c K : ℝ}
    (hs : sourceWithin s c K) :
    sourceWithin (weightedSource s w hw_le) c K :=
  hs

private theorem join_source_in_band {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool} {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    (j : Fin m) (hj : j < p) :
    Function.support (Q j hj).source.value ⊆
      (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).domain := by
  intro z hz
  have hnz : (Q j hj).source.value z ≠ 0 := Function.mem_support.mp hz
  have hsupp := (Q j hj).source.support
  have hmech := (Q j hj).mechanism
  unfold SourceMechanism.region at hsupp
  rw [hmech] at hsupp
  dsimp only at hsupp
  have hcollar : z ∈ (T.geometry.room sign j).collar := hsupp (Function.mem_support.mpr hnz)
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  exact (collar_inward_next T.geometry hjnext hcollar).1

/-- The sources of a glued value from its parts, keeping their constants.
Source: 03-separation.tex:174–205,270–294,379–411. -/
theorem glueSourcesAt_of_parts {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} (sign : Bool) {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (P : ∀ j (hj : j ≤ p), PieceSourcesAt E H sign j ((piece j hj).jet []))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    {N : ℕ} {c K : ℝ} (hcount : ∀ j hj, (P j hj).count ≤ N)
    (hP : ∀ j hj q, sourceWithin ((P j hj).source q) c K) (hQ : ∀ j hj, sourceWithin (Q j hj).source c K) :
    ∃ Src : GlueSources E sign p H (σ.glue sign (pieceJets piece)),
      Src.sourceCount ≤ m * N + m ∧ ∀ q, sourceWithin (Src.source q) c K := by
  let j_fin : Fin (p.val + 1) → Fin m := fun j => ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) p.isLt⟩
  have hj_fin : ∀ j : Fin (p.val + 1), j_fin j ≤ p := fun j => by change j.val ≤ p.val; omega
  let j_join_fin : Fin p.val → Fin m := fun j => ⟨j.val, lt_trans j.isLt p.isLt⟩
  have hj_join : ∀ j : Fin p.val, j_join_fin j < p := fun j => by change j.val < p.val; exact j.isLt
  let next_fin : Fin p.val → Fin m := fun j => ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (hj_join j)) p.isLt⟩
  have hnext_le : ∀ j : Fin p.val, next_fin j ≤ p := fun j => by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt (hj_join j)

  let Idx := (Σ j : Fin (p.val + 1), Fin (P (j_fin j) (hj_fin j)).count) ⊕ Fin p.val
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let srcBand : Idx → Fin m := fun x =>
    match x with
    | Sum.inl ⟨j, _⟩ => j_fin j
    | Sum.inr j => next_fin j
  have srcBand_le : ∀ x : Idx, srcBand x ≤ p := by
    intro x
    cases x with
    | inl j => exact hj_fin j.1
    | inr j => exact hnext_le j
  let srcOfIdx : ∀ x : Idx, PacketSource E sign (srcBand x) H := fun x =>
    match x with
    | Sum.inl ⟨j, q⟩ => weightedSource ((P (j_fin j) (hj_fin j)).source q)
        (bandWeight σ sign (j_fin j) (hj_fin j))
        (fun z hz => norm_bandWeight_le_one σ sign (j_fin j) (hj_fin j) hz)
    | Sum.inr j => (Q (j_join_fin j) (hj_join j)).source

  have h_in_band : ∀ q, Function.support (srcOfIdx (e q)).value ⊆
      (T.geometry.room sign (srcBand (e q))).domain := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro z hz
      have hnz : (srcOfIdx (Sum.inl ⟨j, q_piece⟩)).value z ≠ 0 := Function.mem_support.mp hz
      dsimp [srcOfIdx] at hnz
      have h_piece_nz : ((P (j_fin j) (hj_fin j)).source q_piece).value z ≠ 0 := by
        intro h0
        apply hnz
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hsupp := (P (j_fin j) (hj_fin j)).support q_piece (Function.mem_support.mpr h_piece_nz)
      dsimp [srcBand]
      exact hsupp
    · dsimp [srcOfIdx, srcBand]
      exact join_source_in_band σ piece Q (j_join_fin j_join) (hj_join j_join)

  have h_stops : ∀ q z, (srcOfIdx (e q)).value z ≠ 0 → srcBand (e q) < p →
      signedHeight sign z < (T.geometry.room sign (srcBand (e q))).good z.re +
        (T.geometry.room sign (srcBand (e q))).collarWidth z.re := by
    intro q z
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      have hnz_s : ((P (j_fin j) (hj_fin j)).source q_piece).value z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hz_dom := (P (j_fin j) (hj_fin j)).support q_piece (Function.mem_support.mpr hnz_s)
      have hs : (T.geometry.room sign (j_fin j)).start < z.re := by
        simpa only [T.geometry.common_start] using hz_dom.1
      have hnz_w : bandWeight σ sign (j_fin j) (hj_fin j) z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, zero_mul]
      exact bandWeight_stops_at_join σ sign (hj_fin j) hlt hs hnz_w
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      exact join_source_stops_at_join σ piece Q (j_join_fin j_join) (hj_join j_join) hlt hval

  have hcount_bound : Fintype.card Idx ≤ m * N + m := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum_le : (∑ j : Fin (p.val + 1), (P (j_fin j) (hj_fin j)).count) ≤ (p.val + 1) * N := by
      have h1 : (∑ j : Fin (p.val + 1), (P (j_fin j) (hj_fin j)).count) ≤ ∑ j : Fin (p.val + 1), N :=
        Finset.sum_le_sum (fun j _ => hcount (j_fin j) (hj_fin j))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hp_le : (p.val + 1) * N ≤ m * N := by
      have : p.val + 1 ≤ m := p.isLt
      nlinarith
    have hp_m : p.val ≤ m := le_of_lt p.isLt
    omega

  have h_within : ∀ q, sourceWithin (srcOfIdx (e q)) c K := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · dsimp [srcOfIdx]
      exact weightedSource_sourceWithin ((P (j_fin j) (hj_fin j)).source q_piece) _ _
        (hP (j_fin j) (hj_fin j) q_piece)
    · dsimp [srcOfIdx]
      exact hQ (j_join_fin j_join) (hj_join j_join)

  have h_exact : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ (σ.glue sign (pieceJets piece)) z Complex.I -
        Complex.I * fderiv ℝ (σ.glue sign (pieceJets piece)) z 1 =
      ∑ q, (srcOfIdx (e q)).value z := by
    intro z hz hwin
    change pathDefect (σ.glue sign (pieceJets piece)) z = ∑ q, (srcOfIdx (e q)).value z
    have h_sum_reindex : (∑ q, (srcOfIdx (e q)).value z) =
        (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) +
        ∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z := by
      have hsum1 : (∑ q, (srcOfIdx (e q)).value z) = ∑ x : Idx, (srcOfIdx x).value z :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum1, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [h_sum_reindex]
    rcases coupled_domain_closed_cover T.geometry sign p z hz with ⟨j₀, hj₀, hclosed⟩ | ⟨j₀, hj₀, hcollar⟩
    · have hjoin_zero : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp [srcOfIdx]
        exact join_source_val_zero_on_closed_piece σ piece Q hj₀ hclosed (j_join_fin j) (hj_join j)
      rw [hjoin_zero, add_zero]
      let j₀_idx : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀⟩
      have hpiece_sum : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ q : Fin (P (j_fin j₀_idx) (hj_fin j₀_idx)).count,
            ((P (j_fin j₀_idx) (hj_fin j₀_idx)).source q).value z := by
        have hsingle : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
            ∑ q : Fin (P (j_fin j₀_idx) (hj_fin j₀_idx)).count,
              (srcOfIdx (Sum.inl ⟨j₀_idx, q⟩)).value z := by
          refine Finset.sum_eq_single j₀_idx (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          dsimp [srcOfIdx, weightedSource]
          have hjne : j_fin j ≠ j₀ := by intro h; apply hne; ext; exact congr_arg (fun (x : Fin m) => x.val) h
          have hw0 := bandWeight_on_closed_piece σ sign hj₀ hclosed (j_fin j) (hj_fin j)
          rw [if_neg hjne] at hw0
          simp only [hw0, zero_mul, Finset.sum_const_zero]
        rw [hsingle]
        dsimp [srcOfIdx, weightedSource]
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        have hw1 := bandWeight_on_closed_piece σ sign hj₀ hclosed (j_fin j₀_idx) (hj_fin j₀_idx)
        rw [if_pos heq] at hw1
        simp only [hw1, one_mul]
      rw [hpiece_sum]
      have hz_adm : z ∈ T.admittedRegion H sign (j_fin j₀_idx) .band := by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact ⟨Hilbert16.PackageProofs.TerminalIsolation.coupledClosedInterior_belowSide
          T.geometry hj₀ hclosed hz, hwin⟩
      have hexact := (P (j_fin j₀_idx) (hj_fin j₀_idx)).exact z hz_adm
      rw [← hexact]
      have hloc := (σ.glue_local sign (pieceJets piece)).1 (j_fin j₀_idx) (hj_fin j₀_idx) z (by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact hclosed)
      rw [pathDefect_congr hloc]
      have hjet : pieceJets piece (j_fin j₀_idx) = (piece (j_fin j₀_idx) (hj_fin j₀_idx)).jet [] := by
        unfold pieceJets
        rw [dif_pos (hj_fin j₀_idx)]
      rw [hjet]
      rfl
    · let j₀_join : Fin p.val := ⟨j₀.val, hj₀⟩
      let j₀_piece : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀.le⟩
      let next_piece : Fin (p.val + 1) := ⟨j₀.val + 1, Nat.succ_lt_succ hj₀⟩
      let jA := j_fin j₀_piece
      let hjA := hj_fin j₀_piece
      let jB := j_fin next_piece
      let hjB := hj_fin next_piece
      let jJ := j_join_fin j₀_join
      let hjJ := hj_join j₀_join
      have heqA : jA = j₀ := by ext; rfl
      have heqB_val : jB.val = j₀.val + 1 := rfl
      have hjnext : j₀.val + 1 < m := by have := p.isLt; change j₀.val < p.val at hj₀; omega
      let next : Fin m := ⟨j₀.val + 1, hjnext⟩
      have heqB : jB = next := by ext; rfl
      obtain ⟨hzA', hzB'⟩ := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_mem_collar hdomain hj₀ hjnext hcollar hwin
      obtain ⟨hbA', hbB', _⟩ := Hilbert16.PackageProofs.TerminalIsolation.coupledCollar_belowSide_next T.geometry hjnext hcollar
      have haA : z ∈ T.admittedRegion H sign jA .band := by rw [heqA]; exact ⟨hbA', hwin⟩
      have haB : z ∈ T.admittedRegion H sign jB .band := by rw [heqB]; exact ⟨hbB', hwin⟩
      have hzA : z ∈ (T.geometry.room sign jA).domain ∩
          E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩ := by rw [heqA]; exact hzA'
      have hzB : z ∈ (T.geometry.room sign jB).domain ∩
          E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩ := by rw [heqB]; exact hzB'
      let χ := (σ.rule sign j₀ hj₀).value
      let a := (piece jA hjA).jet []
      let b := (piece jB hjB).jet []

      have hjoin_sum : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) =
          (Q jJ hjJ).source.value z := by
        refine Finset.sum_eq_single j₀_join (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        dsimp [srcOfIdx]
        have hjne : j_join_fin j ≠ j₀ := by
          intro h
          apply hne
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        exact join_source_val_zero_of_ne σ piece Q hj₀ (hj_join j) hjne hcollar
      rw [hjoin_sum]
      have hcollar' : z ∈ (T.geometry.room sign jJ).collar := by
        have : jJ = j₀ := by ext; rfl
        rwa [this]
      have hQ_val := (Q jJ hjJ).value_on_collar z hcollar' hwin
      have ha_val : ((piece jJ hjJ.le).jet []) z = a z := by
        have hj_eq : jJ = jA := by ext; rfl
        cases hj_eq
        rfl
      have hb_val : ((piece ⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩
          (by change jJ.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjJ)).jet []) z = b z := by
        have hj_eq : (⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩ : Fin m) = jB := by ext; rfl
        cases hj_eq
        rfl
      have hrule_eq : (σ.rule sign jJ hjJ).value = χ := by
        have : jJ = j₀ := by ext; rfl
        cases this
        rfl
      rw [ha_val, hb_val, hrule_eq] at hQ_val
      change (Q jJ hjJ).source.value z = (b z - a z) * pathDefect χ z at hQ_val
      rw [hQ_val]

      let S : Finset (Fin (p.val + 1)) := {j₀_piece, next_piece}
      have hne_pieces : j₀_piece ≠ next_piece := by
        intro h
        have := congr_arg Fin.val h
        dsimp [j₀_piece, next_piece] at this
        omega
      have hsum_S : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ j ∈ S, ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z := by
        have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
        refine (Finset.sum_subset hS_sub (fun j _ hj_not_in_S => ?_)).symm
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not_in_S
        dsimp [srcOfIdx, weightedSource]
        have hne1 : j_fin j ≠ j₀ := by
          intro h
          apply hj_not_in_S.1
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        have hne2 : (j_fin j).val ≠ j₀.val + 1 := by
          intro h
          apply hj_not_in_S.2
          ext
          exact h
        have hw := bandWeight_on_collar σ sign hj₀ hcollar (j_fin j) (hj_fin j)
        rw [if_neg hne1, if_neg hne2] at hw
        simp only [hw, zero_mul, Finset.sum_const_zero]
      rw [hsum_S]
      have hnot_mem : j₀_piece ∉ ({next_piece} : Finset (Fin (p.val + 1))) := by
        simp only [Finset.mem_singleton]
        exact hne_pieces
      rw [Finset.sum_insert hnot_mem, Finset.sum_singleton]
      dsimp [srcOfIdx, weightedSource]
      have hwA := bandWeight_on_collar σ sign hj₀ hcollar jA hjA
      rw [if_pos heqA] at hwA
      have hwB := bandWeight_on_collar σ sign hj₀ hcollar jB hjB
      have hB_ne : jB ≠ j₀ := by intro h; have := congr_arg Fin.val h; omega
      rw [if_neg hB_ne, if_pos heqB_val] at hwB
      rw [hwA, hwB]
      have hP_A : (∑ q : Fin (P jA hjA).count, (1 - χ z) * ((P jA hjA).source q).value z) =
          (1 - χ z) * pathDefect a z := by
        rw [← Finset.mul_sum]
        rw [← (P jA hjA).exact z haA]
        rfl
      have hP_B : (∑ q : Fin (P jB hjB).count, χ z * ((P jB hjB).source q).value z) =
          χ z * pathDefect b z := by
        rw [← Finset.mul_sum]
        rw [← (P jB hjB).exact z haB]
        rfl
      rw [hP_A, hP_B]

      have ha_diff : DifferentiableAt ℝ a z := by
        have hopen : IsOpen ((T.geometry.room sign jA).domain ∩
            E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩) :=
          (Hilbert16.Separation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn E sign jA p ell (piece jA hjA)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzA)).differentiableAt (by simp)
      have hb_diff : DifferentiableAt ℝ b z := by
        have hopen : IsOpen ((T.geometry.room sign jB).domain ∩
            E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩) :=
          (Hilbert16.Separation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn E sign jB p ell (piece jB hjB)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzB)).differentiableAt (by simp)
      have hχ_diff : DifferentiableAt ℝ χ z := by
        have hopen := inner_collar_isOpen T.geometry sign j₀ hjnext
        exact ((σ.rule sign j₀ hj₀).smooth.contDiffAt (hopen.mem_nhds hcollar)).differentiableAt (by simp)

      have hloc := (σ.glue_local sign (pieceJets piece)).2.1 j₀ hj₀ z hcollar
      have hjetA : pieceJets piece j₀ = a := by
        have : j₀ = jA := by ext; rfl
        rw [this]
        unfold pieceJets
        rw [dif_pos hjA]
      have hjetB : pieceJets piece ⟨j₀.val + 1, by omega⟩ = b := by
        have : (⟨j₀.val + 1, by omega⟩ : Fin m) = jB := by ext; rfl
        rw [this]
        unfold pieceJets
        rw [dif_pos hjB]
      simp only [hjetA, hjetB] at hloc
      rw [pathDefect_congr hloc]
      rw [pathDefect_interpolation hχ_diff ha_diff hb_diff]

  let Src : GlueSources E sign p H (σ.glue sign (pieceJets piece)) := {
    sourceCount := Fintype.card Idx
    sourceBand := fun q => srcBand (e q)
    sourceBand_le := fun q => srcBand_le (e q)
    source := fun q => srcOfIdx (e q)
    source_in_band := h_in_band
    source_stops_at_join := h_stops
    exact_defect := h_exact
  }
  exact ⟨Src, hcount_bound, h_within⟩

end Hilbert16.Separation

