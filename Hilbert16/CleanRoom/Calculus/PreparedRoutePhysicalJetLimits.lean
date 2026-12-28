import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Realization
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorDerivatives
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent jets of positive scalars on the selected free clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}
  {Q : RealPacketField Tag F n b} {f : Space (n+k) → ℝ}

/-- The selected derivative cores of the original positive operand
retain both positive and strictly positive support. The derivative
uses the current calculated core and its own restricted real domain.
Source: `04-calculus.tex:197–205,356–402,561–605`. -/
theorem exists_selected_independent_jet (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (word : List (Fin (n+k))) :
    ∃ U : RealPacketField Tag F n b, ComplexDatumLaw U.core ∧ PacketRestriction C U.core ∧
      EqOn U.value (ambientJet word f) U.core.realDomain ∧ U.Positive ∧
      ((∀ sign ν, (Q.core.tree.array sign).coeff ν ≠ 0 → 0 < ν) →
        ∀ sign ν, (U.core.tree.array sign).coeff ν ≠ 0 → 0 < ν) := by
  induction word with
  | nil => exact ⟨Q, law, cut, read, pos, id⟩
  | cons i rest ih =>
    obtain ⟨R, Rlaw, Rcut, Rvalue, Rpos, Rstrict⟩ := ih
    let J := Calculation.selectedDerivative R.core Rlaw i
    let Jlaw := Calculation.derivative_law R.core Rlaw i
    have identity : ∀ x ∈ J.core.realDomain,
        J.core.realFunction x = (ambientJet (i :: rest) f x : ℂ) :=
      Calculation.derivative_real_identity Rlaw i Rvalue
    let U := realize J.core Jlaw (fun x hx => by rw [identity x hx, Complex.ofReal_im])
    refine ⟨U, Jlaw, packetRestriction_comp Rcut J.restriction, ?_, J.positive Rpos, ?_⟩
    · intro x hx
      exact (congrArg Complex.re (identity x hx)).trans (Complex.ofReal_re _)
    · exact fun h => J.strict_positive (Rstrict h)

/-- Each independent jet has a finite limit at the actual selected
inputs. Strict support gives zero as the value of every such limit.
Source: `04-calculus.tex:197–205,356–402,561–605`; `05-elimination.tex:741–772`. -/
theorem selected_independent_jet_limit (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (x : ℕ → Space (n+k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (B.point (clock a)))
    (word : List (Fin (n+k))) :
    ∃ l : ℝ, Tendsto (fun a => ambientJet word f (x a)) atTop (𝓝 l) ∧
      ((∀ sign ν, (Q.core.tree.array sign).coeff ν ≠ 0 → 0 < ν) → l = 0) := by
  obtain ⟨U, Ulaw, Ucut, Uvalue, Upos, Ustrict⟩ := exists_selected_independent_jet law cut read pos word
  obtain ⟨L⟩ := limit_of_positive U Ulaw Upos
  refine ⟨L.value b, OrdinaryPacketLimit.tendsto_of_frozen (A := B) L Ucut Uvalue
    x clock grows ordinary free, ?_⟩
  intro strict
  have zero : (U.core.tree.array true).coeff 0 = 0 := by
    by_contra absent
    exact (lt_irrefl 0) (Ustrict strict true 0 absent)
  rw [L.zero_coefficient] at zero
  have germ : ((fun t : Space n => (L.value t : ℂ)) : Germ (𝓝 b) ℂ) =
      ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) := congrArg Subtype.val zero
  exact Complex.ofReal_injective ((Germ.coe_eq.mp germ).self_of_nhds.trans Complex.ofReal_zero.symm)

private theorem bounded_operator_jets_of_word_limits {D : ℕ} {f : Space D → ℝ} {x : ℕ → Space D}
    (an : ∀ᶠ a in atTop, AnalyticAt ℝ f (x a)) (order : ℕ)
    (jets : ∀ word : List (Fin D), word.length ≤ order → ∃ l : ℝ,
      Tendsto (fun a => ambientJet word f (x a)) atTop (𝓝 l)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ q ≤ order, ‖iteratedFDeriv ℝ q f (x a)‖ ≤ K := by
  classical
  let I := Σ q : Fin (order+1), Fin q.val → Fin D
  let jet (i : I) := ambientJet (List.ofFn i.2) f
  have limits (i : I) : ∃ l : ℝ, Tendsto (fun a => jet i (x a)) atTop (𝓝 l) :=
    jets (List.ofFn i.2) (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.1.isLt)
  choose l limit using limits
  let K : ℝ := ∑ i : I, (|l i| + 1) + 1
  have B : 0 < K := by
    have nonneg : 0 ≤ ∑ i : I, (|l i| + 1) := Finset.sum_nonneg fun i _ => by positivity
    unfold K
    linarith
  have pays (i : I) : |l i| + 1 ≤ K :=
    (Finset.single_le_sum (f := fun i : I => |l i| + 1)
      (fun j _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have bound (i : I) : ∀ᶠ a in atTop, |jet i (x a)| ≤ K := by
    have close := (limit i).norm.eventually (gt_mem_nhds (lt_add_one ‖l i‖))
    exact close.mono fun a ha => (by simpa only [Real.norm_eq_abs] using ha.le :
      |jet i (x a)| ≤ |l i| + 1).trans (pays i)
  let d : ℝ := (D : ℝ) + 1
  have d₁ : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg D)
  refine ⟨d ^ order * K, by positivity, ?_⟩
  filter_upwards [an, Filter.eventually_all.mpr bound] with a analytic bounded q hq
  refine (norm_iteratedFDeriv_le_words analytic q K B.le ?_).trans ?_
  · intro w hw
    subst q
    simpa only [jet, List.ofFn_get] using bounded ⟨⟨w.length, Nat.lt_succ_of_le hq⟩, w.get⟩
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg D) (le_add_of_nonneg_right zero_le_one) q).trans
        (pow_le_pow_right₀ d₁ hq)) B.le

/-- Positive support gives a simultaneous finite operator-norm bound
for every derivative of a selected finite word through the chosen order.
Source: `04-calculus.tex:197–205,356–402,561–605`; `05-elimination.tex:741–772`. -/
theorem selected_positive_operator_jets (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (x : ℕ → Space (n+k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (B.point (clock a)))
    (an : ∀ᶠ a in atTop, AnalyticAt ℝ f (x a)) (tail : List (Fin (n+k))) (order : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ q ≤ order,
      ‖iteratedFDeriv ℝ q (ambientJet tail f) (x a)‖ ≤ K := by
  apply bounded_operator_jets_of_word_limits (an.mono fun _ ha => analyticAt_ambientJet ha tail) order
  intro word _
  obtain ⟨l, limit, _⟩ := selected_independent_jet_limit law cut read pos
    x clock grows ordinary free (word ++ tail)
  exact ⟨l, by simpa only [ambientJet_append] using limit⟩

/-- The operator derivative of each fixed order of the strict width
converges to zero along the selected actual inputs.
Source: `04-calculus.tex:197–205,356–402,561–605`; `05-elimination.tex:741–772`. -/
theorem selected_strict_operator_jets (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (strict : ∀ sign ν, (Q.core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (x : ℕ → Space (n+k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (B.point (clock a)))
    (an : ∀ᶠ a in atTop, AnalyticAt ℝ f (x a)) (q : ℕ) :
    Tendsto (fun a => iteratedFDeriv ℝ q f (x a)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let dim : ℝ := (n+k : ℕ)
  let δ := ε / (dim ^ q + 1)
  have dim₀ : 0 ≤ dim := Nat.cast_nonneg _
  have δ₀ : 0 < δ := by dsimp [δ]; positivity
  have enough : dim ^ q * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [mul_add, mul_one, mul_comm (dim ^ q) ε]
    exact lt_add_of_pos_right _ hε
  have each (word : Fin q → Fin (n+k)) :
      ∀ᶠ a in atTop, |ambientJet (List.ofFn word) f (x a)| ≤ δ := by
    obtain ⟨l, limit, zero⟩ := selected_independent_jet_limit law cut read pos
      x clock grows ordinary free (List.ofFn word)
    rw [zero strict] at limit
    have small := limit.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < δ by simpa using δ₀))
    exact small.mono fun a ha => by simpa only [Real.norm_eq_abs] using ha.le
  filter_upwards [an, Filter.eventually_all.mpr each] with a analytic words
  rw [dist_zero_right]
  refine (norm_iteratedFDeriv_le_words analytic q δ δ₀.le ?_).trans_lt enough
  intro word size
  subst q
  simpa only [List.ofFn_get] using words word.get

#print axioms exists_selected_independent_jet
#print axioms selected_independent_jet_limit
#print axioms selected_positive_operator_jets
#print axioms selected_strict_operator_jets

end Hilbert16.CleanRoom.Route
