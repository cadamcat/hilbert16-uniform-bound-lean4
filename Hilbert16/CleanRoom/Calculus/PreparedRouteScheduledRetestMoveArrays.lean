import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Signed coefficient germs through paired ordinary moves -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {l l' : ℕ} {c : Space l} {c' : Space l'} {M : Move E.b c} {N : Move D.b c'}
  (old : Move.ScheduledPreparedMove M E.slots E.anchors)
  (new : Move.ScheduledPreparedMove N D.slots D.anchors)
  (σ : Fin l ↪ Fin l') (base : ∀ i, c' (σ i) = c i)

local notation "out" => p.afterPairedMove old new σ base

private theorem ordinary_project (x : Space (D.n + D.k)) :
    packetOrdinaryInput (p.project x) = coordinateSelector (𝕜 := ℝ) p.ordinary (packetOrdinaryInput x) :=
  by
    funext i
    simp only [packetOrdinaryInput, project, Fin.append_left, coordinateSelector_apply]

theorem move_ordinary_commutes
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) (t : Space l') :
    coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary t) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) σ t) := by
  let x := Fin.append t (0 : Space D.k)
  have read : packetOrdinaryInput (n := l') (k := D.k) x = t :=
    funext fun i => Fin.append_left _ _ i
  have projected : packetOrdinaryInput (n := l) (k := E.k) ((out).project x) =
      coordinateSelector (𝕜 := ℝ) σ t := by
    funext i
    change (out).project x (Fin.castAdd E.k i) = t (σ i)
    simp only [project, afterPairedMove, ScheduledPreparedChain.endpoint, x, Fin.append_left]
    rfl
  have h := p.ordinary_project (N.input D.k x)
  erw [commute, M.ordinary_input_eq, N.ordinary_input_eq, read, projected] at h
  exact h.symm

/-- Pullback by commuting ordinary substitutions preserves the
signed coefficient germs and the zeros at every unused exponent.
Source: `04-calculus.tex:95–109,1089–1137`. -/
theorem move_retainsArray
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x))
    {U : PairedArray E.m E.n E.b} {W : PairedArray D.m D.n D.b}
    {U' : PairedArray E.m l c} {W' : PairedArray D.m l' c'}
    (keep : p.RetainsArray U W)
    (oldGerm : Stage.ordinaryGerms M.ordinary U U')
    (newGerm : Stage.ordinaryGerms N.ordinary W W') :
    (out).RetainsArray U' W' := by
  constructor
  · intro sign γ
    let μ := raiseExponent p.node γ
    let f : Germ (𝓝 E.b) ℂ := (U sign).coeff γ
    let g : Germ (𝓝 D.b) ℂ := (W sign).coeff μ
    let f' : Germ (𝓝 c) ℂ := (U' sign).coeff γ
    let g' : Germ (𝓝 c') ℂ := (W' sign).coeff μ
    let π : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
    let φ : Space l' →L[ℝ] Space l := coordinateSelector σ
    have hc : φ c' = c := funext base
    have newπ : Tendsto φ (𝓝 c') (𝓝 c) := hc ▸ φ.continuous.continuousAt
    have hb : π D.b = E.b := funext p.base
    have oldπ : Tendsto π (𝓝 D.b) (𝓝 E.b) := hb ▸ π.continuous.continuousAt
    have readOld : g = f.compTendsto π oldπ := congrArg Subtype.val (keep.1 sign γ)
    have pullOld : ((Quotient.out f ∘ π : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ) =
        f.compTendsto π oldπ :=
      congrArg (fun v : Germ (𝓝 E.b) ℂ => v.compTendsto π oldπ) (Quotient.out_eq f)
    have hg : Quotient.out g =ᶠ[𝓝 D.b] Quotient.out f ∘ π :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans (readOld.trans pullOld.symm))
    have hf' : Quotient.out f' =ᶠ[𝓝 c] Quotient.out f ∘ M.ordinary :=
      Germ.coe_eq.mp ((Quotient.out_eq f').trans (oldGerm sign γ))
    have pullNew : ((Quotient.out f' ∘ φ : Space l' → ℂ) : Germ (𝓝 c') ℂ) =
        f'.compTendsto φ newπ :=
      congrArg (fun v : Germ (𝓝 c) ℂ => v.compTendsto φ newπ) (Quotient.out_eq f')
    apply Subtype.ext
    change g' = f'.compTendsto φ newπ
    rw [← pullNew]
    rw [show g' = ((Quotient.out g ∘ N.ordinary : Space l' → ℂ) : Germ (𝓝 c') ℂ) from newGerm sign μ]
    apply Germ.coe_eq.mpr
    filter_upwards [N.ordinary_tendsto.eventually hg, newπ.eventually hf'] with x hx hy
    simp only [Function.comp_apply] at hx hy ⊢
    exact hx.trans ((congrArg (Quotient.out f)
      (p.move_ordinary_commutes old new σ base commute x)).trans hy.symm)
  · intro sign γ absent
    have zero := congrArg Subtype.val (keep.2 sign γ absent)
    let g : Germ (𝓝 D.b) ℂ := (W sign).coeff γ
    have near : Quotient.out g =ᶠ[𝓝 D.b] (0 : Space D.n → ℂ) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans zero)
    apply Subtype.ext
    change ((W' sign).coeff γ : Germ (𝓝 c') ℂ) = 0
    exact (newGerm sign γ).trans (Germ.coe_eq.mpr (N.ordinary_tendsto.eventually near))

theorem move_backgrounds
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) (background : p.BackgroundArrays) :
    (out).BackgroundArrays := by
  intro i dependent
  exact p.move_retainsArray old new σ base commute (background i dependent)
    ((old.pulled 0).2.2.2.2.2.2.2.2.2.2.1 i)
    ((new.pulled 0).2.2.2.2.2.2.2.2.2.2.1 (p.node i))

/-- Both signs of every slot at every matched position are retained
on the selected clock through the two changes of variables.
Source: `04-calculus.tex:1089–1137`; `05-elimination.tex:254–269`. -/
theorem chronological_move
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) {s : ℕ → ℕ} (prior : p.Chronological (old.clock ∘ s))
    (hs : StrictMono s) (insert : p.sameInsertion (out))
    (instruction : p.step M.instruction N.instruction)
    (hit : ∀ᶠ a in atTop, (out).project (new.regime.point a) = old.regime.point (s (new.clock a))) :
    (out).Chronological (s ∘ new.clock) := by
  have stage := p.matched_move old new σ base prior.1 hs hit commute
  refine p.chronological_move_of_stage old new σ base prior
    ⟨stage.strict, stage.anchors, stage.clock, stage.common, ?_⟩ insert instruction commute
  intro i
  exact p.move_retainsArray old new σ base commute (prior.1.arrays i)
    (old.pulled i).2.2.2.2.2.2.2.2.2.1 (new.pulled (p.slot i)).2.2.2.2.2.2.2.2.2.1

#print axioms move_ordinary_commutes
#print axioms move_retainsArray
#print axioms move_backgrounds
#print axioms chronological_move

end Hilbert16.CleanRoom.ScheduledPreparedRetention
