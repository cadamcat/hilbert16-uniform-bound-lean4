import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # The ambient chart formula for normalization jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus Hilbert16.ImplicitRoots

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Transport along an equality of formulas leaves the jet function unchanged. -/
private theorem formulaEvaluation_jet_cast {Tag : Type} {Core : PacketCore Tag F n b}
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {E : PacketEvaluation Core T}
    {f g : PacketFormula Core} (h : f = g) {Dom : Set ℂ} (ev : FormulaEvaluation E f Dom)
    (wd : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (cast (congrArg (fun f => FormulaEvaluation E f Dom) h) ev).jet wd z = ev.jet wd z := by
  subst h
  rfl

/-- On a current room of the chart core, each logarithm representative is the common
determination, and its exponential is the single-valued chart scale. -/
private theorem exp_room_logarithm (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (sign : Bool) (band : Fin m)
    (room : CurrentRoom ((X.jet array).toCore X.nodes_pos) sign band)
    {x : ComplexSpace (n + k)} (hx : x ∈ room.domain) (i : Fin m) :
    Complex.exp ((((X.jet array).toCore X.nodes_pos).logarithm sign band i).value
        (room.logarithm i) x) =
      flagScales X.extension x i := by
  have hlift : room.logarithm i = room.lift := room.logarithm_lift i
  have hxdom : x ∈ flagLogDomain X.extension room.lift := by
    rw [← hlift]
    exact ((room.mem_domain x).mp hx).1 i
  have hval :
      (((X.jet array).toCore X.nodes_pos).logarithm sign band i).value (room.logarithm i) x =
        flagLogarithms X.extension room.lift x i :=
    congrArg (fun t => (flagLogarithm X.extension i).value t x) hlift
  rw [hval]
  exact exp_flagLogarithms X.extension room.lift hxdom i

/-- The current monomial of the negated exponent is the displayed normalization
exponential in the chart scales. The two minuses, one from the monomial and one
from the negated request, cancel. -/
private theorem monomialValue_eq_flagScaleExp (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (sign : Bool) (req : NormalizationRequest m)
    (room : CurrentRoom ((X.jet array).toCore X.nodes_pos) sign req.band)
    {x : ComplexSpace (n + k)} (hx : x ∈ room.domain) :
    room.monomialValue (fun l => -req.exponent l) x =
      Complex.exp (∑ l, (req.exponent l : ℂ) * flagScales X.extension x l) := by
  unfold CurrentRoom.monomialValue
  apply congrArg Complex.exp
  have hscale : ∀ i,
      Complex.exp ((((X.jet array).toCore X.nodes_pos).logarithm sign req.band i).value
          (room.logarithm i) x) =
        flagScales X.extension x i :=
    fun i => exp_room_logarithm X array sign req.band room hx i
  have hsum : (∑ i, (((fun l => -req.exponent l) i : ℂ) *
        Complex.exp ((((X.jet array).toCore X.nodes_pos).logarithm sign req.band i).value
          (room.logarithm i) x))) =
      ∑ i, -((req.exponent i : ℂ) * flagScales X.extension x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hscale i, Complex.ofReal_neg, ← neg_mul]
  rw [hsum, Finset.sum_neg_distrib, neg_neg]


/-- A chart normalization's independent jets are those of its single-valued exponential formula.
Use bandMonomial_local_coverage and evaluation_jet_at_representative for chartNormalization.
On the representative's open CurrentRoom.domain, its logarithms are flagLogarithms of their
common lift; exp_flagLogarithms replaces their exponentials by flagScales. Thus monomialValue
agrees there with the displayed global formula. Use complexIndependentJet_congr on that
open neighbourhood, then cancel the two negatives in chartNormalization's exponent.
Source: `04-calculus.tex:95–109,315–354`. -/
theorem MixedChargeChart.normalization_jet_eq (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    (sign : Bool) (r : NormalizationRequest m) (w : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign r.band).domain) :
    (chartNormalization Ev sign r).jet w z =
      complexIndependentJet w
        (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l))
        (T.input z) := by
  let Core := (X.jet array).toCore X.nodes_pos
  let γ : Space m := fun l => -r.exponent l
  have hform : PacketFormula.normalization (C := Core) sign r.band (fun i => -γ i) =
      PacketFormula.normalization (C := Core) sign r.band r.exponent := by
    apply congrArg (PacketFormula.normalization (C := Core) sign r.band)
    funext i
    exact neg_neg (r.exponent i)
  have hjet : (chartNormalization Ev sign r).jet w z =
      (bandMonomialEvaluation Ev sign r.band γ).jet w z := by
    have hs : chartNormalization Ev sign r =
        cast (congrArg (fun f => FormulaEvaluation Ev f (T.geometry.room sign r.band).domain) hform)
          (bandMonomialFormulaEvaluation Ev sign r.band γ) := rfl
    rw [hs, formulaEvaluation_jet_cast hform
      (bandMonomialFormulaEvaluation Ev sign r.band γ) w z]
    rfl
  rw [hjet]
  obtain ⟨_W, room, _hW, hWz, htag, hcov⟩ :=
    bandMonomial_local_coverage Ev sign r.band γ z hz
  have hroom : T.input z ∈ room.domain := hcov z ⟨hWz, hz⟩
  rw [evaluation_jet_at_representative (bandMonomialEvaluation Ev sign r.band γ) hz
    ⟨room, hroom, htag⟩ w]
  have hagree : EqOn (room.monomialValue γ)
      (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l))
      room.domain :=
    fun x hx => monomialValue_eq_flagScaleExp X array sign r room hx
  exact complexIndependentJet_congr room.domain_open hagree w hroom

end Hilbert16.MixedLayers
