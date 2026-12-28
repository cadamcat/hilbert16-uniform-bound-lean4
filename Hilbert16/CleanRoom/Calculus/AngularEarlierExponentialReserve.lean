import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReserve
import Hilbert16.CleanRoom.Calculus.AngularExpBackgroundReserve
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The source reserve on the selected exponential band

The original root estimates provide the evaluated domains, safe columns
and transition cuts. On their ready domains, the exponential source
decomposition can use the prescribed reserve of the original sources.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:315–354,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.PacketCalculus Filter Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)} {V : PacketAtlas Tag F n b}

/-- Both evaluations use the same lifted representative near the given
point of their open common domain. Its defect therefore agrees there. -/
private theorem tailLiftedDefect_eq (L₁ L₂ : ∀ a, TailEvalOn R V (E a))
    (a : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n+k))) (direction : DefectDirection (n+k))
    {z : ℂ} (h₁ : z ∈ (L₁ a).domain sign ⟨j.castSucc, α⟩)
    (h₂ : z ∈ (L₂ a).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((L₁ a).raw sign ⟨j.castSucc, α⟩) word direction z =
      liftedDefect ((L₂ a).raw sign ⟨j.castSucc, α⟩) word direction z := by
  have jets (v : List (ComplexDerivativeSlot (n+k))) (y : ℂ)
      (g₁ : y ∈ (L₁ a).domain sign ⟨j.castSucc, α⟩) (g₂ : y ∈ (L₂ a).domain sign ⟨j.castSucc, α⟩) :=
    liftedEvaluation_jet_agree ((L₁ a).raw sign ⟨j.castSucc, α⟩)
      ((L₂ a).raw sign ⟨j.castSucc, α⟩) (((L₁ a).lift sign j α).trans ((L₂ a).lift sign j α).symm)
      rfl y g₁ g₂ v
  cases direction with
  | independent l =>
    simp only [liftedDefect, jets _ z h₁ h₂]
  | path =>
    have eq : ((L₁ a).raw sign ⟨j.castSucc, α⟩).jet word =ᶠ[𝓝 z]
        ((L₂ a).raw sign ⟨j.castSucc, α⟩).jet word := by
      filter_upwards [((L₁ a).domain_open sign _).mem_nhds h₁,
        ((L₂ a).domain_open sign _).mem_nhds h₂] with y hy₁ hy₂
      exact jets word y hy₁ hy₂
    simp only [liftedDefect, eq.fderiv_eq]

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)
  (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))

open private repValue from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

/-- Keep the chosen band's original evaluation and transition estimates.
The new source decomposition is copied from the full-room representative
on the common ready domain, with the same lift at every use. -/
theorem expBackgroundRoot_reserveTransport
    (RE : BandRootEstimates BA) (demand : ∀ R hR, RE.demand R hR = symbolDemand C p hp R) :
    BandRootReserveTransport RE (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨X⟩ := RE.bounds R hR hG W hW ι A E B K hK hside
  have base : (symbolDemand C p hp R).Refines W := demand R hR ▸ hW
  let L := fun a => RE.evaluate R hR W hW (A.test a) (E a)
  let Y := fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W base (A.test a) (E a)
  have cut : (bandPart p 0 R).backstep ≤ W.backstep := base.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Hs, expr, count, prec, P, reserve, hprec, _, hres1, common, reserve_ge, get⟩ :=
    exponentialBandSources_atReserve C p l (bandPart p 0 R) W cut
      (fun _ hw => base.2.2.1 (symbolDemand_derivatives C p hp R hw)) ι A E B Y
      (fun a sign j α ha => by
        have level : j = p := Fin.ext (bandPart_label_level ha)
        subst j
        by_cases eq : (⟨p.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
        · rw [eq, (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W base
            (A.test a) (E a)).1]
        · rw [(expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W base
            (A.test a) (E a)).1 sign _ eq rfl]
          exact Set.subset_univ _)
      (fun a => (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W base (A.test a) (E a)).2.1)
      (fun a sign j α => (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W base
        (A.test a) (E a)).2.2 sign ⟨j.castSucc, α⟩)
  let H : RateThreshold m := ⟨X.threshold.comparisons ++ Hs.comparisons⟩
  have includes : ∀ e ∈ X.threshold.comparisons, e ∈ H.comparisons :=
    fun _ h => List.mem_append_left _ h
  have ready (a : ι) (u : ℝ) (hr : H.Ready (A.test a).path u) :
      X.threshold.Ready (A.test a).path u := fun e he => hr e (includes e he)
  obtain ⟨terms, count_le, precision_le, prefactor_le, cost_le, joins, origins⟩ :=
    get H (fun e he => includes e (X.threshold_base e he)) (fun _ h => List.mem_append_right _ h)
  let C' := max X.constant P
  have hC : X.constant ≤ C' := le_max_left _ _
  have region (a : ι) (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
      (hz : z ∈ ((A.test a).onTail (bandPart p 0 R) (L a).room).mainRegion (bandPart p 0 R) H sign j α) :
      z ∈ ((A.test a).onTail (bandPart p 0 R) (Y a).room).mainRegion (bandPart p 0 R) H sign j α := hz
  have original (a : ι) (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
      (hz : z ∈ ((A.test a).onTail (bandPart p 0 R) (L a).room).mainRegion (bandPart p 0 R) H sign j α) :
      z ∈ ((A.test a).onTail (bandPart p 0 R) (L a).room).mainRegion (bandPart p 0 R) X.threshold sign j α :=
    ⟨⟨hz.1.1, hz.1.2.1, ready a _ hz.1.2.2⟩, hz.2⟩
  have domain (a : ι) (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
      (hz : z ∈ ((A.test a).onTail (bandPart p 0 R) (L a).room).mainRegion (bandPart p 0 R) H sign j α) :
      z ∈ (L a).domain sign ⟨j.castSucc, α⟩ :=
    X.coverage a sign _ z (original a sign j α hz).1.2
      (PacketTest.mainDemandAt_mono ((A.test a).ownerRegion_onTail_subset (L a).room) hz.2)
  let src (a : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (ha : (bandPart p 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word) (hw : word ∈ (bandPart p 0 R).derivatives) (direction) :
      TailSourcesOn (L a) sign j α word direction H := {
    count := (terms a sign j α ha word hw direction).count
    cutoff := (terms a sign j α ha word hw direction).cutoff
    source := (terms a sign j α ha word hw direction).source
    domain := fun _ hz => domain a sign j α hz
    exact_sum := fun z hz => (tailLiftedDefect_eq L Y a sign j α word direction
      (domain a sign j α hz) ((terms a sign j α ha word hw direction).domain (region a sign j α hz))).trans
      ((terms a sign j α ha word hw direction).exact_sum z (region a sign j α hz))
    root_count := (terms a sign j α ha word hw direction).root_count }
  let LB : Hilbert16.OwningSymbols.TailLabelBoundsOn (bandPart p 0 R) BA.atlas A E B L := {
    X.toTailLabelBoundsOn with
    constant := C'
    constant_positive := X.constant_positive.trans_le hC
    threshold := H
    threshold_expressions := fun e he => (List.mem_append.mp he).elim
      (X.threshold_expressions e) (expr e)
    coverage := fun a sign α z hz used => X.coverage a sign α z ⟨hz.1, ready a _ hz.2⟩ used
    threshold_base := fun e he => includes e (X.threshold_base e he)
    growth := by
      intro a sign j α word hw z hz
      have hy := ((A.test a).onTail (bandPart p 0 R) (L a).room).geometry.scale_re_positive
        (j := j) le_rfl hz.1.1.1
      exact (X.growth a sign j α word hw z (original a sign j α hz)).trans
        (add_le_add (mul_le_mul_of_nonneg_right hC hy.le)
          (mul_le_mul_of_nonneg_right hC (FreePath.enteringExceptional_nonnegative (A.test a).path j)))
    side_growth := by
      intro a sign j α word hw z hz hused
      have hy := ((A.test a).onTail (bandPart p 0 R) (L a).room).geometry.scale_re_positive
        (j := j) le_rfl hz.1.1
      exact (X.side_growth a sign j α word hw z ⟨hz.1, hz.2.1, ready a _ hz.2.2⟩ hused).trans
        (mul_le_mul_of_nonneg_right hC hy.le)
    safe_columns := fun a u ha => (X.safe_columns a u ha).mono (ready a) hC
    sourceCount := count
    sourcePrecision := prec
    sourcePrecision_positive := hprec
    sources := src
    source_count := count_le
    source_precision := precision_le
    source_prefactor := fun a sign j α ha word hw direction q =>
      (prefactor_le a sign j α ha word hw direction q).trans (le_max_right _ _)
    source_cost := cost_le }
  refine ⟨{ X with toTailLabelBoundsOn := LB }, ?_⟩
  change TailSourceFactorOutput B LB (B.joinReserve ^ 1)
  rw [pow_one]
  refine ⟨B.joinReserve_positive.le, common, ⟨reserve, reserve_ge, hres1, ?_⟩, ?_⟩
  · intro a sign j α ha word hw direction q r hr
    obtain ⟨s, eq, hm, hs, hj, active, cmp⟩ := joins a sign j α ha word hw direction q r hr
    exact ⟨s, eq, hm, hs, hj, fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset (L a).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, cmp⟩
  · intro a sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hj, mech, cost, prec, lower, active⟩ := origins a sign j α ha word hw direction q
    exact ⟨s, hm, hs, hj, mech, cost, prec, lower, fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset (L a).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩

end

#print axioms expBackgroundRoot_reserveTransport

end Hilbert16.CleanRoom
