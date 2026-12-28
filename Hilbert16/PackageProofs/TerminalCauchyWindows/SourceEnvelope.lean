import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
# Uniform envelopes for normalized terminal sources

The common source count, precision and cost exponent give one exponential
envelope for the actual derivative defect of the glued terminal values.
Source: 03-separation.tex:1128–1147,1357–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

/-- A positive doubly exponential cost gives an exponential envelope with
an explicit amplitude. Source: 03-separation.tex:765–794,1357–1374. -/
theorem exp_neg_double_exp_le (P c x : ℝ) (hP : 0 < P) (hc : 0 < c) :
    Real.exp (-P * Real.exp (c * Real.exp x)) ≤
      (P * c * Real.exp 1)⁻¹ * Real.exp (-x) := by
  let t := P * c * Real.exp x
  have ht : 0 < t := mul_pos (mul_pos hP hc) (Real.exp_pos x)
  have hcost : c * Real.exp x ≤ Real.exp (c * Real.exp x) := by
    linarith [Real.add_one_le_exp (c * Real.exp x)]
  have hdecay : Real.exp (-P * Real.exp (c * Real.exp x)) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hcost hP.le]
  apply (mul_le_mul_iff_of_pos_left ht).mp
  calc
    t * Real.exp (-P * Real.exp (c * Real.exp x)) ≤ t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hdecay ht.le
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one t
    _ = t * ((P * c * Real.exp 1)⁻¹ * Real.exp (-x)) := by
      simp only [t, Real.exp_neg]
      field_simp

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- A normalized terminal source retains the common precision and prefactor
on every point where its cost has the common lower bound.
Source: 03-separation.tex:1128–1147,1357–1374. -/
theorem terminal_source_bound {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier)
    {M P c : ℝ} (hM : 0 < M) (hP : 0 < P) (hc : 0 < c)
    (hconstant : I.constant ≤ M) (hprecision : P ≤ I.precision)
    (sign : Bool) (j : Fin (I.next.coupled.packet () sign).sourceCount) (z : ℂ)
    (hleft : I.left ≤ z.re)
    (hcost : (I.source sign j).value z ≠ 0 →
      Real.exp (c * Real.exp z.re) ≤ (I.source sign j).cost z) :
    ‖(I.source sign j).value z‖ ≤
      M * (P * c * Real.exp 1)⁻¹ * Real.exp (-z.re) := by
  by_cases hnz : (I.source sign j).value z = 0
  · rw [hnz, norm_zero]
    positivity
  have hraw : ((I.next.coupled.packet () sign).source j).value z ≠ 0 := by
    intro hzero
    apply hnz
    rw [I.source_value, hzero, zero_mul]
  have hdomain := (I.next.coupled.packet () sign).source_in_band j
    (Function.mem_support.mpr hraw)
  have hestimate := (I.source sign j).estimate z hdomain (I.ready_forward z.re hleft)
  have hpref : (I.source sign j).prefactor ≤ M :=
    (I.source_prefactor sign j).trans hconstant
  have hprec : P ≤ (I.source sign j).precision :=
    hprecision.trans (I.source_precision sign j)
  have hmul : P * Real.exp (c * Real.exp z.re) ≤
      (I.source sign j).precision * (I.source sign j).cost z :=
    mul_le_mul hprec (hcost hnz) (Real.exp_pos _).le
      (hP.le.trans hprec)
  calc
    ‖(I.source sign j).value z‖ ≤
        (I.source sign j).prefactor * Real.exp (-(I.source sign j).precision *
          (I.source sign j).cost z) := hestimate
    _ ≤ M * Real.exp (-P * Real.exp (c * Real.exp z.re)) := by
      apply mul_le_mul hpref _ (Real.exp_pos _).le hM.le
      apply Real.exp_le_exp.mpr
      nlinarith only [hmul]
    _ ≤ M * ((P * c * Real.exp 1)⁻¹ * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_left (exp_neg_double_exp_le P c z.re hP hc) hM.le
    _ = _ := by ring

/-- The actual glued defect of a family of terminal isolations has a common
exponential envelope. The source costs are required only on the selected
regions, and the left columns may vary with the family member.
Source: 03-separation.tex:1128–1147,1357–1374. -/
theorem terminal_defect_envelope {ι : Type}
    (selected : ι → SelectedCoupledPrefix V p ell)
    (earlier : ∀ i, EarlierTerminalZero (selected i) a)
    (isolated : ∀ i, TerminalIsolation (selected i) a last (earlier i))
    (region : ι → Bool → Set ℂ)
    (hregion : ∀ i sign, region i sign ⊆
      terminalCoupledDomain (isolated i).narrowing.geometry sign p)
    (left : ι → ℝ) (hleft : ∀ i, (isolated i).left < left i)
    (M P c : ℝ) (hM : 0 < M) (hP : 0 < P) (hc : 0 < c)
    (hconstant : ∀ i, (isolated i).constant ≤ M)
    (hprecision : ∀ i, P ≤ (isolated i).precision)
    (count : ℕ)
    (hcount : ∀ i sign, ((isolated i).next.coupled.packet () sign).sourceCount ≤ count)
    (hcost : ∀ i sign j z, z ∈ region i sign → left i < z.re →
      ((isolated i).source sign j).value z ≠ 0 →
      Real.exp (c * Real.exp z.re) ≤ ((isolated i).source sign j).cost z) :
    ∃ B : ℝ, 0 < B ∧ ∀ i z, (∃ sign, z ∈ region i sign) → left i < z.re →
      ‖pathDefect (lateralGlue
        (fun sign => terminalCoupledDomain (isolated i).narrowing.geometry sign p)
        (isolated i).value) z‖ ≤ B * Real.exp (-z.re) := by
  let K := M * (P * c * Real.exp 1)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(count : ℝ) * K + 1, by positivity, ?_⟩
  rintro i z ⟨sign, hz⟩ hafter
  have hdom := hregion i sign hz
  have hIleft : (isolated i).left < z.re := (hleft i).trans hafter
  have hderiv := fderiv_lateralGlue (isolated i).domain_open (isolated i).overlap hdom
  rw [pathDefect, hderiv, (isolated i).exact_defect sign z hdom hIleft]
  have hterm : ∀ j, ‖((isolated i).source sign j).value z‖ ≤ K * Real.exp (-z.re) := by
    intro j
    exact terminal_source_bound (isolated i) hM hP hc (hconstant i) (hprecision i)
      sign j z hIleft.le (hcost i sign j z hz hafter)
  calc
    ‖∑ j, ((isolated i).source sign j).value z‖ ≤
        ∑ j, ‖((isolated i).source sign j).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ((isolated i).next.coupled.packet () sign).sourceCount,
        K * Real.exp (-z.re) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = (((isolated i).next.coupled.packet () sign).sourceCount : ℝ) *
        (K * Real.exp (-z.re)) := by simp
    _ ≤ (count : ℝ) * (K * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount i sign)) (by positivity)
    _ ≤ ((count : ℝ) * K + 1) * Real.exp (-z.re) := by
      nlinarith [Real.exp_pos (-z.re)]

end Hilbert16.PackageProofs.TerminalCauchyWindows
