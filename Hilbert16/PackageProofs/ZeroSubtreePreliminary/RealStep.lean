import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Real decay after isolating a deeper zero child

A bounded child on the same real path pays its positive normalizing
exponent. The comparison between the determination and reference scales
loses only the fixed factor exp 1.
Source: 03-separation.tex:1240–1264.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- The determination's exponential scale is positive and compares with the
reference scale on the real ray. Source: 03-separation.tex:321–433,1258–1264. -/
theorem reference_scale_le_real_determination
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (hjl : j ≤ l) (u : ℝ) (hroom : (u : ℂ) ∈ (geometry.room sign j).domain)
    (herror : geometry.error.value u ≤ 1) :
    0 < ((geometry.determination sign j).scale l (u : ℂ)).re ∧
      P.scale l u ≤ Real.exp 1 * ((geometry.determination sign j).scale l (u : ℂ)).re := by
  let L := (geometry.determination sign j).logarithm l (u : ℂ)
  have him : L.im = 0 := by
    have h := geometry.angular_imaginary sign j l (u : ℂ) hjl hroom
    simp only [Complex.ofReal_im, mul_zero, zero_mul, sub_zero, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hL : L = (L.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hre : ((geometry.determination sign j).scale l (u : ℂ)).re = Real.exp L.re := by
    change (Complex.exp L).re = _
    rw [hL, ← Complex.ofReal_exp, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  refine ⟨by rw [hre]; exact Real.exp_pos _, ?_⟩
  have h := geometry.angular_real sign j l (u : ℂ) hjl hroom
  rw [Complex.ofReal_re] at h
  have hle : P.referenceLog l u ≤ L.re + 1 := by
    have := (abs_le.mp h).1
    change -geometry.error.value u ≤ L.re - P.referenceLog l u at this
    linarith
  change Real.exp (P.referenceLog l u) ≤ _
  rw [hre]
  calc
    _ ≤ Real.exp (L.re + 1) := Real.exp_le_exp.mpr hle
    _ = Real.exp 1 * Real.exp L.re := by rw [Real.exp_add]; ring

/-- Raw bounds on both real determinations imply preliminary decay for
any proxy on the same selected coupling. Source: 03-separation.tex:799–806. -/
theorem prefix_preliminary_of_real_decay (G : SelectedCoupledPrefix V p ell)
    (B : CoupledProxyFamily G.coupled)
    (decay : ∀ N : ℝ, 0 < N → ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        M * Real.exp (-N * G.test.path.scale p u)) :
    PreliminaryCoupledDecay G.coupled B := by
  intro i N hN
  obtain ⟨M, start, hM, hbound⟩ := decay N hN
  refine ⟨M, start, hM, ?_⟩
  intro u hu hz
  obtain ⟨sign, hsign⟩ := hz
  rw [B.value_on i sign hsign]
  cases i
  exact hbound sign u hu

/-- A deeper real estimate bounds the isolated child, giving any prescribed
smaller parent decay order. Source: 03-separation.tex:1253–1264. -/
theorem real_decay_of_isolated_child (G : SelectedCoupledPrefix V p ell)
    {a : ℝ} {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (N : ℝ) (hN : 0 < N) (hNa : N * Real.exp 1 ≤ a)
    (childDecay : ∀ N' : ℝ, 0 < N' → ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
      ‖(I.next.coupled.packet () sign).value (u : ℂ)‖ ≤
        M * Real.exp (-N' * I.next.test.path.scale ⟨p.val + 1, hp⟩ u)) :
    ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        M * Real.exp (-N * G.test.path.scale p u) := by
  obtain ⟨M, startChild, hM, hchild⟩ := childDecay 1 zero_lt_one
  have hready : ∀ᶠ u : ℝ in atTop, I.far.threshold.Ready I.next.test.path u :=
    by
      apply (eventually_all_finite (List.finite_toSet I.far.threshold.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := I.far.expressions e he
      exact (hte ▸ I.next.family.comparisons_diverge () t ht).eventually
        (eventually_ge_atTop e.2)
  have herror : ∀ᶠ u : ℝ in atTop, G.test.geometry.error.value u ≤ 1 :=
    (G.test.geometry.error.tends_zero.eventually (eventually_lt_nhds zero_lt_one)).mono
      (fun _ hu => hu.le)
  obtain ⟨startReady, hReady⟩ := eventually_atTop.mp hready
  obtain ⟨startError, hError⟩ := eventually_atTop.mp herror
  let start := max (max startChild startReady)
    (max startError (max G.test.geometry.commonStart I.next.test.geometry.commonStart + 1))
  refine ⟨M, start, hM, ?_⟩
  intro sign u hu
  have huChild : startChild ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huReady : startReady ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huError : startError ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huBoth : max G.test.geometry.commonStart I.next.test.geometry.commonStart + 1 ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have huG : G.test.geometry.commonStart < u := by linarith [le_max_left G.test.geometry.commonStart I.next.test.geometry.commonStart]
  have huNext : I.next.test.geometry.commonStart < u := by linarith [le_max_right G.test.geometry.commonStart I.next.test.geometry.commonStart]
  have hold := real_mem_coupled_domain G.test.geometry sign p u huG
  have hnext := real_mem_coupled_domain I.next.test.geometry sign ⟨p.val + 1, hp⟩ u huNext
  have hid := I.real_identity sign u hold hnext (hReady u huReady)
  have hbounded : ‖(I.next.coupled.packet () sign).value (u : ℂ)‖ ≤ M := by
    have hexp : Real.exp (-1 * I.next.test.path.scale ⟨p.val + 1, hp⟩ u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.exp_pos (I.next.test.path.referenceLog ⟨p.val + 1, hp⟩ u); change -1 * Real.exp _ ≤ 0; linarith)
    exact (hchild sign u huChild).trans ((mul_le_mul_of_nonneg_left hexp hM.le).trans_eq (mul_one M))
  have hroot : C.firstBand ≤ p := by change C.firstBand.val ≤ p.val; rw [C.firstBand_zero]; omega
  have hrootStart : (G.test.geometry.room sign C.firstBand).start < u := by
    rw [G.test.geometry.common_start]; exact huG
  obtain ⟨hpos, hcompare⟩ := reference_scale_le_real_determination G.test.geometry sign C.firstBand p hroot u
    (G.test.geometry.root_ray C.firstBand C.firstBand_zero sign u hrootStart) (hError u huError)
  have hweight : N * G.test.path.scale p u ≤ a * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re := by
    calc
      _ ≤ N * (Real.exp 1 * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re) := mul_le_mul_of_nonneg_left hcompare hN.le
      _ = (N * Real.exp 1) * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNa hpos.le
  have hnorm := congrArg norm hid
  rw [norm_mul, Complex.norm_exp] at hnorm
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnorm
  have hbound : ‖(G.coupled.packet () sign).value (u : ℂ)‖ *
      Real.exp (a * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re) ≤ M :=
    hnorm.symm.trans_le hbounded
  have hquot := (le_div_iff₀ (Real.exp_pos _)).mpr hbound
  calc
    _ ≤ M / Real.exp (a * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re) := hquot
    _ = M * Real.exp (-a * ((G.test.geometry.determination sign C.firstBand).scale p (u : ℂ)).re) := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM.le

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
