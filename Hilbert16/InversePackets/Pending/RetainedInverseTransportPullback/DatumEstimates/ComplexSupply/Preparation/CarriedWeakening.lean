import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Carried families at a weaker request

A family of a request is read at every request with fewer demands, on the same paths and the same ordinary
tests. The rooms are cut at the later start and the Taylor order may be lower. One bound of the angular heights
and the higher real jets pay the omitted Taylor terms.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57,110–122,745–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.InversePackets.DatumEstimates

/-- The Taylor terms between two orders are paid by the real jets on bounded heights. -/
private theorem taylor_tail_le {N M : ℕ} (reference : ℝ → ℂ) (u v height K : ℝ) (nonneg : 0 ≤ K)
    (hv : |v| ≤ height) (bound : ∀ a ≤ N, ‖realJet a reference u‖ ≤ K) (order : M ≤ N) :
    ‖realTaylor N reference u v - realTaylor M reference u v‖ ≤
      ((N + 1 : ℕ) : ℝ) * (K * (max 1 height) ^ N) * |v| ^ (M + 1) := by
  unfold realTaylor
  rw [Finset.sum_range_sub_sum_range (Nat.add_le_add_right order 1)]
  have term : ∀ a ∈ (Finset.range (N + 1)).filter (fun a => M + 1 ≤ a),
      ‖(Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * realJet a reference u‖ ≤
        K * (max 1 height) ^ N * |v| ^ (M + 1) := by
    intro a ha
    obtain ⟨inside, above⟩ := Finset.mem_filter.mp ha
    have le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp inside)
    have denominator : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
    have power : |v| ^ a ≤ (max 1 height) ^ N * |v| ^ (M + 1) := by
      rw [← Nat.sub_add_cancel above, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg v) _)
      exact (pow_le_pow_left₀ (abs_nonneg v) (hv.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans le))
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    refine (mul_le_mul ((div_le_self (pow_nonneg (abs_nonneg v) a) denominator).trans power) (bound a le)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_sum_le_of_le _ term).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have count : (((Finset.range (N + 1)).filter fun a => M + 1 ≤ a).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
  ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R O : PacketRequest m n k b} {ι : Type}

/-- The Taylor controls of a family give those of the same family read at a weaker request, at its own order.
Source: `04-calculus.tex:46–57,110–122,745–786`. -/
theorem ordinaryTaylorControl_of_weaken {A : ControlledPacketTests F b O ι} {B : ControlledPacketTests F b R ι}
    (fit : R.Refines O) (same : ∀ i, B.test i = (A.test i).weaken fit)
    (taylor : Nonempty (OrdinaryTaylorControl A O.taylorOrder)) :
    Nonempty (OrdinaryTaylorControl B R.taylorOrder) := by
  obtain ⟨H⟩ := taylor
  have level : R.taylorOrder ≤ O.taylorOrder := fit.2.2.2.2.2.2.2.2.2.1
  have cut (i : ι) : (A.test i).workingAnchor - O.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  let height := A.commonBound ^ 2
  let C := H.constant * (1 + (max 1 height) ^ O.taylorOrder * ((O.taylorOrder + 1 : ℕ) + 1))
  have base : 1 ≤ max 1 height := le_max_left _ _
  have powers : 0 ≤ (max 1 height) ^ O.taylorOrder * ((O.taylorOrder + 1 : ℕ) + 1 : ℝ) := by positivity
  have large : H.constant ≤ C := le_mul_of_one_le_right H.constant_positive.le (by linarith)
  have tests : B.test = fun i => (A.test i).weaken fit := funext same
  unfold OrdinaryTaylorControl
  rw [tests]
  refine ⟨{
    constant := C
    constant_positive := H.constant_positive.trans_le large
    smallJets := H.smallJets
    real_jet_bound := fun i j a ha u hu forward =>
      (H.real_jet_bound i j a (ha.trans level) u hu ((cut i).trans forward)).trans large
    positive_jet_small := fun L i j a positive ha u hu forward near =>
      H.positive_jet_small L i j a positive (ha.trans level) u hu ((cut i).trans forward) near
    comparison := fun i sign band j u v here forward => ?_ }⟩
  have old := (A.test i).weaken_domain_subset fit here
  have past : (A.test i).workingAnchor - O.backstep ≤ u := (cut i).trans forward
  have hv : |v| ≤ height := by
    simpa using controlledFamily_height_square A A.commonBound le_rfl i sign band _ old
  have hu : (u : ℂ) ∈ (A.test i).ordinary.domain := by
    have after := (A.test i).cut_lt_re_of_mem_room old
    have real : ((u : ℂ) + Complex.I * v).re = u := by simp
    rw [real] at after
    exact A.ordinary_forward_strip i (u : ℂ)
      (by simpa only [Complex.ofReal_re, (A.test i).geometry_backstep] using after)
      (by simpa only [Complex.ofReal_re] using after.le)
      (by simpa using (A.test i).ordinary.halfWidth_positive)
  have tail := taylor_tail_le (fun w => ((A.test i).ordinary.real_reference w j : ℂ)) u v height H.constant
    H.constant_positive.le hv (fun a ha => H.real_jet_bound i j a ha u hu past) level
  have power : |v| ^ (O.taylorOrder + 1) ≤ (max 1 height) ^ O.taylorOrder * |v| ^ (R.taylorOrder + 1) := by
    rw [show O.taylorOrder + 1 = (O.taylorOrder - R.taylorOrder) + (R.taylorOrder + 1) by omega, pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg v) _)
    exact (pow_le_pow_left₀ (abs_nonneg v) (hv.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ base (Nat.sub_le _ _))
  have comparison := (H.comparison i sign band j u v old past).trans
    (mul_le_mul_of_nonneg_left power H.constant_positive.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (realTaylor O.taylorOrder (fun w => ((A.test i).ordinary.real_reference w j : ℂ)) u v) _).trans
    ((add_le_add comparison tail).trans ?_)
  have rest : 0 ≤ H.constant * |v| ^ (R.taylorOrder + 1) :=
    mul_nonneg H.constant_positive.le (pow_nonneg (abs_nonneg v) _)
  calc
    _ = H.constant * ((max 1 height) ^ O.taylorOrder * ((O.taylorOrder + 1 : ℕ) + 1)) *
        |v| ^ (R.taylorOrder + 1) := by ring
    _ ≤ C * |v| ^ (R.taylorOrder + 1) := by
      have split : C * |v| ^ (R.taylorOrder + 1) = H.constant * |v| ^ (R.taylorOrder + 1) +
          H.constant * ((max 1 height) ^ O.taylorOrder * ((O.taylorOrder + 1 : ℕ) + 1)) *
            |v| ^ (R.taylorOrder + 1) := by
        dsimp only [C]
        ring
      rw [split]
      exact le_add_of_nonneg_left rest

/-- A carried family is carried at every weaker request, on the same tests.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,110–122,745–786`. -/
theorem CarriedFamily.weaken {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    {A : ControlledPacketTests F b O ι} (h : CarriedFamily room background sidePower A)
    {B : ControlledPacketTests F b R ι} (fit : R.Refines O) (same : ∀ i, B.test i = (A.test i).weaken fit) :
    CarriedFamily room background sidePower B where
  tuned i := by rw [same i]; exact (h.tuned i).mono (sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _)
  side_power i := by rw [same i]; exact h.side_power i
  references i t past := by
    rw [same i] at past ⊢
    exact h.references i t ((sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans_lt past)
  taylor := ordinaryTaylorControl_of_weaken fit same h.taylor

#print axioms ordinaryTaylorControl_of_weaken
#print axioms CarriedFamily.weaken

end Hilbert16.Blueprint
