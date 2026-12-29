import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.SectionPull
/-! # The zero section with a visible cutoff

The restriction of a list to the ordinary zero section keeps every old raw expression, both
lateral germs, the backgrounds and the logarithms. The cutoff functions are not part of the
restriction: smooth changes of cutoff are made locally in the retained variables. Here every
cutoff of the restricted scalar is one auxiliary rule `1/2 + arctan (Re x₀) / π` in the first
retained coordinate. Its first real derivative never vanishes, so its region is its whole
domain, and every source of the old scalar keeps its support on the section.
Source: `04-calculus.tex:95–122,185–241,1089–1105`; `05-elimination.tex:723–748`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryProducers

section Rule

/-- The auxiliary rule in the first independent coordinate, and one half without coordinates. -/
def visibleRule (N : ℕ) (x : ComplexSpace N) : ℂ :=
  if h : 0 < N then ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ)

theorem visibleRule_of_pos {N : ℕ} (h : 0 < N) (x : ComplexSpace N) :
    visibleRule N x = ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) := by
  simp only [visibleRule, h, dite_true]

theorem contDiff_visibleRule (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (visibleRule N) := by
  by_cases h : 0 < N
  · have same : visibleRule N = fun x : ComplexSpace N =>
        ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) := funext (visibleRule_of_pos h)
    rw [same]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace N => (x ⟨0, h⟩).re :=
      Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) ⟨0, h⟩
        |>.restrictScalars ℝ).contDiff
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace N => 1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi :=
      contDiff_const.add ((Real.contDiff_arctan.comp h1).div_const _)
    exact Complex.ofRealCLM.contDiff.comp h2
  · have same : visibleRule N = fun _ : ComplexSpace N => ((1 / 2 : ℝ) : ℂ) := by
      funext x
      simp only [visibleRule, h, dite_false]
    rw [same]
    exact contDiff_const

/-- The rule is real and lies between zero and one. -/
theorem visibleRule_mem (N : ℕ) (x : ComplexSpace N) :
    (visibleRule N x).im = 0 ∧ 0 ≤ (visibleRule N x).re ∧ (visibleRule N x).re ≤ 1 := by
  by_cases h : 0 < N
  · rw [visibleRule_of_pos h]
    have lower := Real.neg_pi_div_two_lt_arctan (x ⟨0, h⟩).re
    have upper := Real.arctan_lt_pi_div_two (x ⟨0, h⟩).re
    have pi := Real.pi_pos
    have below : -(1 / 2 : ℝ) < Real.arctan (x ⟨0, h⟩).re / Real.pi := by
      rw [lt_div_iff₀ pi]
      linarith
    have above : Real.arctan (x ⟨0, h⟩).re / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ pi]
      linarith
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_re]
      linarith
  · simp only [visibleRule, h, dite_false, Complex.ofReal_im, Complex.ofReal_re]
    norm_num

/-- The visible cutoff: one representative for every determination, all with the rule on the
whole space. -/
def visibleCutoff (Tag : Type) (N : ℕ) : LiftedFunction Tag N where
  Representative := Tag
  tag := id
  domain _ := univ
  domain_open _ := isOpen_univ
  value _ := visibleRule N
  smooth _ := (contDiff_visibleRule N).contDiffOn
  overlap _ _ _ := fun _ _ => rfl

end Rule

section Core

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The zero section of a core with the visible cutoff. Everything else is the pullback.
Source: `04-calculus.tex:95–122,1089–1105`; `05-elimination.tex:723–748`. -/
def sectionCore (C : PacketCore Tag F (n + 1) 0) : PacketCore Tag F n 0 :=
  { pullbackCore C with
    cutoff := fun _ => visibleCutoff Tag (n + k)
    cutoff_real := fun _ _ x _ => visibleRule_mem (n + k) x }

end Core

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) 0} {B : PacketRegimeWitness (Y 0).core}

/-- The zero section with the visible cutoff restricts every old scalar. -/
theorem Move.section_pull_visible (P : RealPacketField Tag F (n + 1) 0) :
    Stage.Pull (Move.section n).ordinary ((Move.section n).input k)
      ((Move.section n).complexInput k) P (sectionCore P.core) :=
  Move.section_pull P

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {c : Space l}
  {P : RealPacketField T G l c} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

end Hilbert16.CleanRoom
