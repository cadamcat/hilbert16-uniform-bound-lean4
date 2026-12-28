import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCoefBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.Retest.PrefixSupport
/-! # Losses of the analytic output at its sources

A source of an output raw is a coefficient times a member's source: it is active only where the
member's source is, with the same cost, and a cutoff mechanism of it is a member's cutoff rule,
whose jets are the member's. The output's raws lose at most a fixed multiple, the length of the
longest completed word, of the losses of the members' letters, plus a constant; so a numerical
loss level of the members' letters gives one of the output's raws.
Source: `03-separation.tex:174–205`, `04-calculus.tex:407–452,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Sources -/

section Sources

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}
  {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m} {Hth : RateThreshold m}

theorem factorSource_value_ne (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) {z : ℂ}
    (h : (factorSource src f lam hlam c hf).value z ≠ 0) : src.value z ≠ 0 := fun h0 =>
  h (show f z * src.value z = 0 by rw [h0, mul_zero])

theorem factorSource_cost (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    (factorSource src f lam hlam c hf).cost = src.cost := rfl

theorem factorSource_mechanism (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    (factorSource src f lam hlam c hf).mechanism = src.mechanism := rfl

theorem factorSource_precision (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    (factorSource src f lam hlam c hf).precision = lam * src.precision := rfl

theorem factorSource_prefactor (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    (factorSource src f lam hlam c hf).prefactor = src.prefactor * Real.exp c := rfl

theorem factorSource_costLower (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    (factorSource src f lam hlam c hf).costLower = src.costLower := rfl

end Sources

/-! ## Mechanisms and cutoffs -/

section Mechanisms

variable (H : RegularOperation A B) (rm : Room A H.domain)

/-- A cutoff mechanism of a member source, seen in the output, is the member's own cutoff
mechanism with its rule placed among the output's cutoffs. -/
theorem memberMechanism_eq_cutoff (e : Fin s) {j : Fin m} {μ : SourceMechanism (A.core e) j}
    {c' : (core H rm).Cutoff} {node : Fin m} {hr : node < j}
    {hd : node ∉ Set.range F.freeNode} {hl : ∀ l, l < j → F.coefficient node l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → j ≤ l}
    (h : memberMechanism H rm e μ = .cutoff c' node hr hd hl cos hc) :
    ∃ c : (A.core e).Cutoff, c' = (show (core H rm).Cutoff from Sum.inr ⟨e, c⟩) ∧
      μ = .cutoff c node hr hd hl cos hc := by
  cases μ with
  | cutoff c node' hr' hd' hl' cos' hc' =>
    change SourceMechanism.cutoff _ node' hr' hd' hl' cos' hc' = _ at h
    cases h
    exact ⟨c, rfl, rfl⟩
  | join i hi => simp [memberMechanism] at h

variable {Rq : PacketRequest m n k b} (T : PacketTest F n b Rq) (E : PacketEvaluation C T)
  (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
  (ready : ∀ᶠ u in atTop, window.Ready T.path u)
  (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α)

/-- The output's evaluation of a member's cutoff rule is the member's. -/
theorem evaluation_cutoff_member_jet (e : Fin s) (c : (A.core e).Cutoff)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((evaluation H rm T E members window ready covers).cutoff
        (show (core H rm).Cutoff from Sum.inr ⟨e, c⟩)).jet w z =
      ((members e).cutoff c).jet w z := rfl

theorem evaluation_cutoffDomain_member (e : Fin s) (c : (A.core e).Cutoff) :
    (evaluation H rm T E members window ready covers).cutoffDomain
        (show (core H rm).Cutoff from Sum.inr ⟨e, c⟩) = (members e).cutoffDomain c := rfl

/-- The output's backgrounds, logarithms and background raws are the frame's. -/
theorem evaluation_background (sign : Bool) (j l : Fin m) :
    (evaluation H rm T E members window ready covers).background sign j l =
      E.background sign j l := rfl

theorem evaluation_backgroundRaw (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (evaluation H rm T E members window ready covers).backgroundRaw l sign α =
      E.backgroundRaw l sign α := rfl

theorem evaluation_backgroundRawDomain (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (evaluation H rm T E members window ready covers).backgroundRawDomain l sign α =
      E.backgroundRawDomain l sign α := rfl

end Mechanisms

/-! ## Losses of the output raws -/

theorem loss_numerics {X A₀ V ε' U K' ε : ℝ} {K₀ : ℕ} (hX : X ≤ A₀ + K₀ * V)
    (hV : V ≤ ε' * U + K') (habs : (K₀ : ℝ) * ε' ≤ ε) (hU : 0 ≤ U) :
    X ≤ ε * U + (A₀ + K₀ * K') := by
  have h1 : (K₀ : ℝ) * V ≤ K₀ * (ε' * U + K') :=
    mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
  have h2 : (K₀ : ℝ) * ε' * U ≤ ε * U := mul_le_mul_of_nonneg_right habs hU
  have h3 : (K₀ : ℝ) * (ε' * U + K') = K₀ * ε' * U + K₀ * K' := by ring
  linarith

section Raw

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  {T : PacketTest F n b Rq}

/-- **The loss of an output raw.** At a point where the members cover their zero prefix and the
letters of the completed words of a label at the output's determination, with the zero-prefix
tuple in the operation's domain and the derivatives of the operation along it of jets at most
`K`, if the members' letters lose at most `V ≥ 0`, the output's raw loses at most a constant plus
`K₀ V`, `K₀` the length of the longest completed word. -/
theorem raw_loss_at (Eout : PacketEvaluation (core H rm) T)
    (Emem : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (d : Fin (m + 1))
    (α : Space d.val) {z : ℂ} (hzP : z ∈ Eout.domain sign ⟨d, α⟩)
    (hL : ∀ i (ν : Space d.val), ((Emem i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨d, 0⟩)
    (hzb : ∀ i, ∀ ν ∈ wordLetters A sign d α i,
      z ∈ (Emem i).domain sign ⟨d, exponentCoordinates d.val ν⟩)
    (hU0 : (fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z) ∈ H.domain)
    {r : ℕ} {K V : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hcoeff : ∀ (y : ComplexSpace (n + k) → ComplexSpace s) (W : Set (ComplexSpace (n + k))),
      IsOpen W → T.input z ∈ W → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) W) →
      MapsTo y W H.domain →
      (∀ i w, complexIndependentJet w (fun x => y x i) (T.input z) =
        ((Emem i).raw sign ⟨d, 0⟩).jet w z) →
      ∀ p ≤ maxWordLength A sign d α, ∀ col : Fin p → Fin s,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) H.value (y x)) (T.input z)‖ ≤ K)
    (hb : ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r →
      logPlusNorm (((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z) ≤ V)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    logPlusNorm ((Eout.raw sign ⟨d, α⟩).jet w z) ≤
      Real.log (max 1 ((Fintype.card (CompletedPrefixTaylorIndex A sign d α) : ℝ) *
        ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ maxWordLength A sign d α))) +
        maxWordLength A sign d α * V := by
  have hM : 1 ≤ Real.exp V := Real.one_le_exp hV
  have h := raw_jet_le_at H rm Eout Emem sign d α hzP hL hz0 hzb hU0 hK hM hcoeff
    (fun i ν hν w' hw' => (norm_le_exp_logPlusNorm _).trans
      (Real.exp_le_exp.mpr (hb i ν hν w' hw'))) w hw
  have h' : ‖(Eout.raw sign ⟨d, α⟩).jet w z‖ ≤
      ((Fintype.card (CompletedPrefixTaylorIndex A sign d α) : ℝ) *
        ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ maxWordLength A sign d α)) *
        Real.exp V ^ maxWordLength A sign d α := by
    refine h.trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  have h'' := (logPlusNorm_le_of_norm_le h').trans (log_max_one_mul_pow_le hM _)
  rwa [Real.log_exp] at h''

/-- **A numerical loss level of the output raws.** If the members' letters lose at most
`ε' U + K'` and `K₀ ε' ≤ ε`, the output's raw loses at most `ε U` plus a constant. -/
theorem raw_loss_level (Eout : PacketEvaluation (core H rm) T)
    (Emem : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (d : Fin (m + 1))
    (α : Space d.val) {z : ℂ} (hzP : z ∈ Eout.domain sign ⟨d, α⟩)
    (hL : ∀ i (ν : Space d.val), ((Emem i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨d, 0⟩)
    (hzb : ∀ i, ∀ ν ∈ wordLetters A sign d α i,
      z ∈ (Emem i).domain sign ⟨d, exponentCoordinates d.val ν⟩)
    (hU0 : (fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z) ∈ H.domain)
    {r : ℕ} {K ε' U K' ε : ℝ} (hK : 0 ≤ K) (hε' : 0 ≤ ε') (hU : 0 ≤ U) (hK' : 0 ≤ K')
    (habs : (maxWordLength A sign d α : ℝ) * ε' ≤ ε)
    (hcoeff : ∀ (y : ComplexSpace (n + k) → ComplexSpace s) (W : Set (ComplexSpace (n + k))),
      IsOpen W → T.input z ∈ W → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) W) →
      MapsTo y W H.domain →
      (∀ i w, complexIndependentJet w (fun x => y x i) (T.input z) =
        ((Emem i).raw sign ⟨d, 0⟩).jet w z) →
      ∀ p ≤ maxWordLength A sign d α, ∀ col : Fin p → Fin s,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) H.value (y x)) (T.input z)‖ ≤ K)
    (hb : ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r →
      logPlusNorm (((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z) ≤
        ε' * U + K')
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    logPlusNorm ((Eout.raw sign ⟨d, α⟩).jet w z) ≤
      ε * U + (Real.log (max 1 ((Fintype.card (CompletedPrefixTaylorIndex A sign d α) : ℝ) *
        ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ maxWordLength A sign d α))) +
        maxWordLength A sign d α * K') :=
  loss_numerics (raw_loss_at H rm Eout Emem sign d α hzP hL hz0 hzb hU0 hK
    (add_nonneg (mul_nonneg hε' hU) hK') hcoeff hb w hw) le_rfl habs hU

end Raw

#print axioms memberMechanism_eq_cutoff
#print axioms raw_loss_at
#print axioms raw_loss_level

end Hilbert16.CleanRoom.PositiveAnalytic
