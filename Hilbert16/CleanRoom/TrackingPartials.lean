import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The first ordinary partials of a tracked slot

An independent ordinary derivative of a positive slot is positive and its
constant coefficient is the derivative of the same ordinary germ. Thus
tracking the anchors suffices to read the limiting first partials even
after earlier coordinates have been solved.
Source: `04-calculus.tex:197–205,356–402,561–586`, `05-elimination.tex:319–328`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

/-- On a slice containing the anchors, a comparison of accuracy one
makes the two values at the anchors tend to the same limit. -/
theorem NearIn.same_limit {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}
    {slice : ℕ → Set (Space N)} {f g : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order 1 f g) (center : ∀ i, a i ∈ slice i)
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    {x y : ℝ} (hf : Tendsto (fun i => f i (a i)) atTop (𝓝 x))
    (hg : Tendsto (fun i => g i (a i)) atTop (𝓝 y)) : x = y := by
  obtain ⟨c, K, hc, _, ev⟩ := h
  have gap : Tendsto (fun i => f i (a i) - g i (a i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using lim.const_mul K)
    filter_upwards [ev, pos] with i hi hp
    have mem : a i ∈ region a ρ power slice c i :=
      ⟨mem_ball_self (mul_pos hc (pow_pos hp _)), center i⟩
    have d := (hi _ mem).2.2 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero, pow_one] at d
  exact sub_eq_zero.mp (tendsto_nhds_unique (hf.sub hg) gap)

namespace StageHistory

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  {t : ℕ → Space (N + K)} {s : ℕ → ℕ}

/-- A positive calculation at tracking points tends to the value at the
base of any analytic representative of its positive-side zero coefficient. -/
theorem tendsto_coefficient_tracking (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    {L : Space N → ℝ} (analytic : AnalyticAt ℝ L c)
    (coeff : (((H.packet f).get ok).core.tree.array true).coeff 0 =
      realCoefficientGerm L analytic) (track : Tracks B.point c t s)
    (inside : ∀ᶠ i in atTop, t i ∈ (Y 0).core.realDomain) :
    Tendsto (fun i => H.value f (t i)) atTop (𝓝 (L c)) := by
  have result := H.packet_result f (Option.some_get ok).symm
  obtain ⟨lim⟩ := H.formula_limit f ok pos
  have conv := limit_at_anchors (P := Y 0) (A := B) result.1 lim true
  rw [coeff] at conv
  change Tendsto _ _ (𝓝 (L c : ℂ)) at conv
  have atB : Tendsto (fun i => H.value f (B.point i)) atTop (𝓝 (L c)) := by
    refine ((Complex.continuous_re.tendsto _).comp conv).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime result.1 B
      (PacketRequest.nonempty M N K c).some] with i hi
    exact result.2.2.1 hi
  exact H.tendsto_value_tracking f ok pos result.1 track inside (atB.comp track.1)

include H in
/-- Each first ordinary partial tends to the corresponding partial of
the representative, with the original free inputs held fixed. -/
theorem tendsto_partial_tracking (l : Fin (d + 1)) (j : Fin N)
    {L : Space N → ℝ} (analytic : AnalyticAt ℝ L c)
    (coeff : ((Y l).core.tree.array true).coeff 0 = realCoefficientGerm L analytic)
    (track : Tracks B.point c t s)
    (inside : ∀ᶠ i in atTop, t i ∈ (Y 0).core.realDomain) :
    Tendsto (fun i => fderiv ℝ (Y l).value (t i) (Pi.single (Fin.castAdd K j) 1))
      atTop (𝓝 (fderiv ℝ L c (Pi.single j 1))) := by
  let Q := Y l
  let law := H.laws l
  let J := Calculation.selectedDerivative Q.core law (Fin.castAdd K j)
  let D := Calculation.derivative_law Q.core law (Fin.castAdd K j)
  let v (x : Space (N + K)) := fderiv ℝ Q.value x (Pi.single (Fin.castAdd K j) 1)
  have exactValue (x) (hx : x ∈ J.core.realDomain) : J.core.realFunction x = (v x : ℂ) :=
    Calculation.derivative_real_identity (Q := Q) (v := Q.value)
      law (Fin.castAdd K j) (fun _ _ => rfl) x hx
  let Z := realize J.core D (fun x hx => by rw [exactValue x hx, Complex.ofReal_im])
  have cut := packetRestriction_comp (H.compatible l) J.restriction
  obtain ⟨limit⟩ := limit_of_positive Z D (J.positive (H.positive l))
  have zero : (J.core.tree.array true).coeff 0 = realCoefficientGerm (ambientJet [j] L)
      (analyticAt_ambientJet analytic [j]) :=
    derivativeRealField_zero_coefficient Q j J (H.positive l) L analytic true coeff
  have every (W : PacketRegimeWitness (Y 0).core) :
      Tendsto (fun a => v (W.point a)) atTop (𝓝 (fderiv ℝ L c (Pi.single j 1))) := by
    have bound := limit_at_anchors (P := Y 0) (A := W) cut limit true
    change Tendsto _ _ (𝓝 (Germ.value ((J.core.tree.array true).coeff 0 : Germ (𝓝 c) ℂ))) at bound
    rw [zero] at bound
    change Tendsto _ _ (𝓝 (fderiv ℝ L c (Pi.single j 1) : ℂ)) at bound
    refine ((Complex.continuous_re.tendsto _).comp bound).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime cut W
      (PacketRequest.nonempty M N K c).some] with a ha
    exact congrArg Complex.re (exactValue _ ha)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact track.test inside (fun x => dist (v x) (fderiv ℝ L c (Pi.single j 1)) < ε)
    fun W => Metric.tendsto_nhds.mp (every W) ε hε

#print axioms NearIn.same_limit
#print axioms tendsto_coefficient_tracking
#print axioms tendsto_partial_tracking

end StageHistory
end Hilbert16.CleanRoom
