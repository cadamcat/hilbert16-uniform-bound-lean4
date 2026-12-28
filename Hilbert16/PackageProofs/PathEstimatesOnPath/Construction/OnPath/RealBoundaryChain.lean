import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealBlockEnd
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# The leading chain at a block boundary

Along the leading chain `n → … → t` of a dependent successor, the
logarithms are bounded below and above by iterated exponentials of `f_t / 2`
and `2 f_t`. Source: 02-flags.tex:449–465.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem JetsAt.const_mul_of_one_le {C : ℝ} {P : ℕ} {f : ℝ → ℝ} {u c : ℝ} (hf : JetsAt S C P f u)
    (hc : 1 ≤ c) (hf1 : 1 ≤ f u) : JetsAt S C P (fun t => c * f t) u := by
  intro r hr hrS
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by linarith)]
  have hC := hf.nonneg_const (le_trans hr hrS) hf1
  have h1 := hf r hr hrS
  have hpl := plog_mono hf1 (show f u ≤ c * f u by nlinarith) P
  have := plog_nonneg hf1 P
  calc c * |iteratedDeriv r f u| ≤ c * (C * f u * plog P (f u)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = C * (c * f u) * plog P (f u) := by ring
    _ ≤ C * (c * f u) * plog P (c * f u) :=
        mul_le_mul_of_nonneg_left hpl (mul_nonneg hC (by nlinarith))

theorem JetsAt.add_expGap {C : ℝ} {P : ℕ} {f : ℝ → ℝ} {u x₀ a : ℝ} (hf : JetsAt S C P f u)
    (hf1 : 1 ≤ f u) (hfs : Smooth f) (hx : 0 < x₀) :
    JetsAt S (C + 1) P (fun t => f t + expGap x₀ a t) u := by
  intro r hr hrS
  have hC := hf.nonneg_const (le_trans hr hrS) hf1
  have hx0 := expGap_pos hx a u
  rw [show (fun t => f t + expGap x₀ a t) = f + expGap x₀ a from rfl,
    iteratedDeriv_add (hfs.contDiffAt r u) ((expGap_smooth x₀ a).contDiffAt r u),
    iteratedDeriv_expGap]
  have hsum : 1 ≤ f u + expGap x₀ a u := by linarith
  have hpl := plog_mono hf1 (show f u ≤ f u + expGap x₀ a u by linarith) P
  have h1 := one_le_plog hsum P
  have := plog_nonneg hf1 P
  calc |iteratedDeriv r f u + expGap x₀ a u| ≤ |iteratedDeriv r f u| + expGap x₀ a u := by
        have := abs_add_le (iteratedDeriv r f u) (expGap x₀ a u)
        rwa [abs_of_pos hx0] at this
    _ ≤ C * f u * plog P (f u) + expGap x₀ a u := by linarith [hf r hr hrS]
    _ ≤ C * (f u + expGap x₀ a u) * plog P (f u + expGap x₀ a u) +
          1 * (f u + expGap x₀ a u) * plog P (f u + expGap x₀ a u) := by
        have e1 : C * f u * plog P (f u) ≤ C * (f u + expGap x₀ a u) * plog P (f u + expGap x₀ a u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) hpl (by positivity)
            (by positivity)
        have e2 : expGap x₀ a u ≤ 1 * (f u + expGap x₀ a u) * plog P (f u + expGap x₀ a u) := by
          nlinarith
        linarith
    _ = (C + 1) * (f u + expGap x₀ a u) * plog P (f u + expGap x₀ a u) := by ring

/-- The rule data at a block boundary, with length and terminal node fixed. -/
theorem boundary_data {l : Fin k} {n : Fin m} (hn : n.val = (F.freeNode l).val + 1)
    (hdep : n ∉ Set.range F.freeNode) :
    ∃ ℓ : ℕ, ∃ t : Fin k, 0 < ℓ ∧
      (∀ s, s < ℓ → LeadingChild F (descendant (F := F) n s) (descendant (F := F) n (s + 1))) ∧
      descendant (F := F) n ℓ = F.freeNode t ∧
      ∀ q, ∃ chain, BoundaryRule A (X.subsequence q) (X.path q) l ℓ chain t := by
  obtain ⟨ℓ, chain₀, t, h₀⟩ := rule_boundary (X.rules 0 l) hn hdep
  have hc0 : chain₀ 0 = n := Fin.ext (by rw [h₀.chain_zero, hn])
  have hdesc := chain_eq_descendant h₀.links
  refine ⟨ℓ, t, h₀.length_pos, fun s hs => ?_, ?_, fun q => ?_⟩
  · have := h₀.links ⟨s, hs⟩
    rw [show (Fin.castSucc ⟨s, hs⟩ : Fin (ℓ + 1)) = ⟨s, by omega⟩ from rfl,
      show (Fin.succ ⟨s, hs⟩ : Fin (ℓ + 1)) = ⟨s + 1, by omega⟩ from rfl,
      hdesc s hs.le, hdesc (s + 1) hs, hc0] at this
    exact this
  · rw [← hc0, ← hdesc ℓ le_rfl]; exact h₀.chain_last
  · obtain ⟨ℓ', chain', t', h'⟩ := rule_boundary (X.rules q l) hn hdep
    have hc0' : chain' 0 = chain₀ 0 := Fin.ext (by rw [h'.chain_zero, h₀.chain_zero])
    have hfree : chain₀ (Fin.last ℓ) ∈ Set.range F.freeNode := ⟨t, h₀.chain_last.symm⟩
    have hfree' : chain' (Fin.last ℓ') ∈ Set.range F.freeNode := ⟨t', h'.chain_last.symm⟩
    have hlen := chain_length_eq h'.links h₀.links hfree' hfree hc0'
    subst hlen
    have hdesc' := chain_eq_descendant h'.links
    have htt : t' = t := by
      apply F.freeNode.injective
      rw [← h'.chain_last, ← h₀.chain_last]
      have e1 := hdesc' ℓ' le_rfl
      have e2 := hdesc ℓ' le_rfl
      rw [show (⟨ℓ', by omega⟩ : Fin (ℓ' + 1)) = Fin.last ℓ' from rfl] at e1 e2
      rw [e1, e2, hc0']
    subst htt
    exact ⟨chain', h'⟩

/-- Iterated exponential bounds along the leading chain. -/
theorem chain_bounds {n : Fin m} {ℓ : ℕ} {t : Fin k}
    (hlinks : ∀ s, s < ℓ → LeadingChild F (descendant (F := F) n s) (descendant (F := F) n (s + 1)))
    (hlast : descendant (F := F) n ℓ = F.freeNode t)
    (hg : ∀ s, s < ℓ → Good V S (descendant (F := F) n s)) (hgt : Good V S (F.freeNode t)) :
    ∀ r, 1 ≤ r → r ≤ ℓ → Tail (startOf V) (fun q u =>
      2 * (Real.exp^[r]) (pathLog V q (F.freeNode t) u / 2) ≤
          pathLog V q (descendant (F := F) n (ℓ - r)) u ∧
        pathLog V q (descendant (F := F) n (ℓ - r)) u ≤
          (Real.exp^[r]) (2 * pathLog V q (F.freeNode t) u) / 2) := by
  have hbig : ∀ R, Tail (startOf V) (fun q u => R ≤ pathLog V q (F.freeNode t) u) := by
    intro R
    refine (hgt.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ hr
    set s := ℓ - (r + 1)
    have hs : s < ℓ := by omega
    have hlc := hlinks s hs
    have hdep := hlc.1
    have hlead := (hg s hs).leading hdep
    have hlo : leadingOf (descendant (F := F) n s) hdep = descendant (F := F) n (s + 1) :=
      leadingChild_unique (leadingChild_leadingOf hdep) hlc
    rw [hlo] at hlead
    set a := F.coefficient (descendant (F := F) n s) (descendant (F := F) n (s + 1))
    set M := coeffMass (F.coefficient (descendant (F := F) n s))
    have ha : 0 < a := hlc.2.2.1
    have hM0 : 0 ≤ M := coeffMass_nonneg _
    have hs1 : s + 1 = ℓ - r := by omega
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- the node before the terminal
      subst hr0
      have hs1' : s + 1 = ℓ := by omega
      rw [hs1', hlast] at hlead
      set R := max (2 * Real.log (8 / (3 * a) + 1)) (Real.log (4 * M + 1))
      refine (hlead.and ((hbig R).and (hbig 0))).mono fun q u _ ⟨⟨l1, l2, _⟩, hR, h0⟩ => ?_
      simp only [Function.iterate_one, zero_add]
      set f := pathLog V q (F.freeNode t) u
      have hR1 : 2 * Real.log (8 / (3 * a) + 1) ≤ f := le_trans (le_max_left _ _) hR
      have hR2 : Real.log (4 * M + 1) ≤ f := le_trans (le_max_right _ _) hR
      have hE1 : 8 / (3 * a) ≤ Real.exp (f / 2) := by
        have : Real.log (8 / (3 * a) + 1) ≤ f / 2 := by linarith
        have := Real.exp_le_exp.2 this
        rw [Real.exp_log (by positivity)] at this; linarith
      have hE2 : 4 * M ≤ Real.exp f := by
        have := Real.exp_le_exp.2 hR2
        rw [Real.exp_log (by positivity)] at this; linarith
      have hsq : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hsq2 : Real.exp (2 * f) = Real.exp f * Real.exp f := by
        rw [← Real.exp_add]; ring_nf
      constructor
      · have : 2 * Real.exp (f / 2) ≤ 3 / 4 * a * Real.exp f := by
          rw [hsq]
          have h1 : 2 ≤ 3 / 4 * a * Real.exp (f / 2) := by
            have := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 3 / 4 * a by positivity)
            rw [show 3 / 4 * a * (8 / (3 * a)) = 2 by field_simp; ring] at this; exact this
          nlinarith [Real.exp_pos (f / 2)]
        linarith
      · have : 2 * M * Real.exp f ≤ Real.exp (2 * f) / 2 := by
          rw [hsq2]; nlinarith [Real.exp_pos f]
        linarith
    · -- an earlier chain node
      have hih := ih hr0 (by omega)
      rw [← hs1] at hih
      set R := max (Real.log (8 / (3 * a) + 1)) (2 * Real.log (4 * M + 1))
      refine (hlead.and (hih.and (hbig (2 * R + 2)))).mono
        fun q u _ ⟨⟨l1, l2, _⟩, ⟨i1, i2⟩, hR⟩ => ?_
      set f := pathLog V q (F.freeNode t) u
      set L' := (Real.exp^[r]) (f / 2)
      set L := (Real.exp^[r]) (2 * f)
      have hL' : f / 2 ≤ L' := exp_iter_ge _ _
      have hL : 2 * f ≤ L := exp_iter_ge _ _
      have hlogM : 0 ≤ Real.log (4 * M + 1) := Real.log_nonneg (by linarith)
      have hE1 : 8 / (3 * a) ≤ Real.exp L' := by
        have : Real.log (8 / (3 * a) + 1) ≤ L' := by
          have := le_max_left (Real.log (8 / (3 * a) + 1)) (2 * Real.log (4 * M + 1)); linarith
        have := Real.exp_le_exp.2 this
        rw [Real.exp_log (by positivity)] at this; linarith
      have hE2 : 4 * M ≤ Real.exp (L / 2) := by
        have : Real.log (4 * M + 1) ≤ L / 2 := by
          have := le_max_right (Real.log (8 / (3 * a) + 1)) (2 * Real.log (4 * M + 1))
          have hR' : R ≤ f := by
            have : 0 ≤ R := le_trans (by linarith) this
            linarith
          linarith
        have := Real.exp_le_exp.2 this
        rw [Real.exp_log (by positivity)] at this; linarith
      simp only [Function.iterate_succ_apply']
      constructor
      · have h1 : Real.exp (2 * L') ≤ Real.exp (pathLog V q (descendant (F := F) n (s + 1)) u) :=
          Real.exp_le_exp.2 i1
        have h2 : 2 * Real.exp L' ≤ 3 / 4 * a * Real.exp (2 * L') := by
          rw [show 2 * L' = L' + L' by ring, Real.exp_add]
          have h3 : 2 ≤ 3 / 4 * a * Real.exp L' := by
            have := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 3 / 4 * a by positivity)
            rw [show 3 / 4 * a * (8 / (3 * a)) = 2 by field_simp; ring] at this; exact this
          nlinarith [Real.exp_pos L']
        have h4 : 3 / 4 * a * Real.exp (2 * L') ≤
            3 / 4 * a * Real.exp (pathLog V q (descendant (F := F) n (s + 1)) u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      · have h1 : Real.exp (pathLog V q (descendant (F := F) n (s + 1)) u) ≤ Real.exp (L / 2) :=
          Real.exp_le_exp.2 i2
        have h2 : 2 * M * Real.exp (L / 2) ≤ Real.exp L / 2 := by
          rw [show L = L / 2 + L / 2 by ring, Real.exp_add]
          rw [show (L / 2 + L / 2) / 2 = L / 2 by ring]
          nlinarith [Real.exp_pos (L / 2)]
        have h3 : 2 * M * Real.exp (pathLog V q (descendant (F := F) n (s + 1)) u) ≤
            2 * M * Real.exp (L / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
