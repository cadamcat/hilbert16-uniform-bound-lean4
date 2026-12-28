import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.SourceGeometry
/-!
Uniform bounds for controlled backgrounds and the inward-buffer estimate
for a dependent cutoff whose leading child is its owning band.
These supply the corresponding cutoff log-cost estimate in §3,
lines 379–411 and 630–704.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

/-- A finite imaginary Taylor polynomial is bounded by its common reference
jet bound times its number of terms on an angular interval of radius one. -/
theorem norm_realTaylor_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hv : |v| ≤ 1) (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v‖ ≤ (N + 1 : ℝ) * M := by
  unfold realTaylor
  calc
    ‖∑ h ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ ≤
      ∑ h ∈ Finset.range (N + 1),
        ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.range (N + 1), M := by
      apply Finset.sum_le_sum
      intro h hh
      have hfac : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos h)
      have hpow : |v| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤ 1 :=
        (div_le_one (zero_lt_one.trans_le hfac)).mpr (hpow.trans hfac)
      have hj := hjet h (by have := Finset.mem_range.mp hh; omega)
      simpa only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_natCast, one_mul] using
        (mul_le_mul hcoeff hj (norm_nonneg _) zero_le_one)
    _ = (N + 1 : ℝ) * M := by simp

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The root band contains the real ray, so its reference bounds apply to
the shared reference jets of every current background determination. -/
theorem controlled_background_reference_jet_bound (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {a : ℕ} (ha : a ≤ R.taylorOrder + 1)
    {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (A.backgroundControl i sign j r).reference u‖ ≤ A.commonBound := by
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hrootstart : ((A.test i).geometry.room sign root).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hroot := (A.test i).geometry.root_ray root rfl sign u hrootstart
  have hdomain := A.background_domain i sign root r ⟨hroot, (A.test i).cut_le_re_of_mem_room hroot⟩
  have heq : (A.backgroundControl i sign j r).reference =
      (A.backgroundControl i sign root r).reference := by
    funext v
    rw [A.background_reference, A.background_reference]
  rw [heq]
  exact ((A.backgroundControl i sign root r).real_jet_bound a ha u ⟨0, by simpa using hdomain⟩).trans
    (A.background_bound i sign root r)

/-- The actual current background has a common bound on every band at
angular height at most one, including bands that omit the real ray. -/
theorem controlled_background_norm_le (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound := by
  let B := A.backgroundControl i sign j r
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hdom : z ∈ B.domain := A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im (by rwa [hsplit])
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hsplit] using hcomparison
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) him
  have herrbound : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      A.commonBound := by
    exact herror.trans ((mul_le_mul_of_nonneg_left hpow B.constant_positive.le).trans
      (by simpa only [mul_one] using A.background_bound i sign j r))
  have htaylor : ‖realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound :=
    norm_realTaylor_le him (fun h hh => controlled_background_reference_jet_bound A
      i sign j r (by omega) hstart)
  have hvalue : B.value z = ((A.test i).geometry.determination sign j).background z r :=
    A.background_value i sign j r hz
  rw [← hvalue]
  change ‖B.value z‖ ≤ _
  calc
    ‖B.value z‖ ≤ ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder B.reference z.re z.im‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (B.value z - realTaylor R.taylorOrder B.reference z.re z.im)
          (realTaylor R.taylorOrder B.reference z.re z.im)
    _ ≤ A.commonBound + (R.taylorOrder + 1 : ℝ) * A.commonBound :=
      add_le_add herrbound htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound := by ring

/-- A positive leading coefficient converts an inward buffer into a lower
bound for the whole signed affine sum. -/
theorem affine_sum_ge_inward_buffer {m : ℕ} (a x : Fin m → ℝ) (j : Fin m)
    {W B : ℝ} (ha : 0 ≤ a j) (hbefore : ∀ l, l < j → a l = 0)
    (hx : ∀ l, j < l → 0 ≤ x l)
    (hlater : ∀ l, j < l → -(a j * W) ≤ a l)
    (hbuffer : W * (∑ l ∈ Finset.univ.filter (j < ·), x l) + B ≤ x j) :
    a j * B ≤ ∑ l, a l * x l := by
  classical
  have hsplit : (∑ l, a l * x l) =
      a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
    have hpoint (l : Fin m) : a l * x l =
        (if l = j then a j * x j else 0) + (if j < l then a l * x l else 0) := by
      rcases lt_trichotomy l j with h | h | h
      · simp [hbefore l h, ne_of_lt h, not_lt_of_gt h]
      · simp [h]
      · simp [ne_of_gt h, h]
    calc
      (∑ l, a l * x l) = ∑ l,
          ((if l = j then a j * x j else 0) + (if j < l then a l * x l else 0)) :=
        Finset.sum_congr rfl (fun l _ => hpoint l)
      _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_filter]
  calc
    a j * B ≤ a j * (x j - W * ∑ l ∈ Finset.univ.filter (j < ·), x l) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), -(a j * W) * x l := by
      rw [← Finset.mul_sum]; ring
    _ ≤ a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_right (hlater l (Finset.mem_filter.mp hl).2)
        (hx l (Finset.mem_filter.mp hl).2)
    _ = ∑ l, a l * x l := hsplit.symm

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- An inward point in an original band retains the leading side buffer
in its dependent logarithm, independently of any source enumeration. -/
theorem dependent_log_ge_owning_buffer (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrj : r < j)
    (hpositive : 0 < F.coefficient r j)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) :
    F.coefficient r j *
        ((A.test i).path.scale j z.re /
          ((A.test i).geometry.constant * Real.rpow
            ((A.test i).path.referenceLog j z.re)
            ((A.test i).geometry.sidePower + 1))) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hweight := Q.leading_buffer i r j hr hrj hpositive hbefore
  have hlater (l : Fin m) (_hjl : j < l) :
      -(F.coefficient r j * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x j hpositive.le hbefore
    (fun l hl => hx l hl.le) hlater (geometry.inward_buffer sign j z hz hside)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

/-- For a cutoff whose leading child is its owning band, the selected large
side weight absorbs all signed later coefficients and leaves the explicit
polynomial buffer, with only a common bounded background subtracted. -/
theorem cutoff_log_ge_owning_buffer (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {r : Fin m} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hnonzero : ((G.packet i sign).source q).value z ≠ 0)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode)
    (hrj : r < (G.packet i sign).sourceBand q)
    (hpositive : 0 < F.coefficient r ((G.packet i sign).sourceBand q))
    (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0) :
    F.coefficient r ((G.packet i sign).sourceBand q) *
        ((A.test i).path.scale ((G.packet i sign).sourceBand q) z.re /
          ((A.test i).geometry.constant * Real.rpow
            ((A.test i).path.referenceLog ((G.packet i sign).sourceBand q) z.re)
            ((A.test i).geometry.sidePower + 1))) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re := by
  exact dependent_log_ge_owning_buffer Q ((G.packet i sign).source_in_band q hnonzero)
    (activeSource_below_own_side Q hz hnonzero).le him hr hrj hpositive hbefore

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_realTaylor_le
#print axioms Hilbert16.Separation.controlled_background_reference_jet_bound
#print axioms Hilbert16.Separation.controlled_background_norm_le
#print axioms Hilbert16.Separation.affine_sum_ge_inward_buffer
#print axioms Hilbert16.Separation.dependent_log_ge_owning_buffer
#print axioms Hilbert16.Separation.cutoff_log_ge_owning_buffer
