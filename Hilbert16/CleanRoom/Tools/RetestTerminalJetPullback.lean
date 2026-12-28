import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
/-! # Independent ordinary terminal jets under coordinate retention -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical Hilbert16.AnalyticOperations
open scoped Topology

variable {n N q : ℕ} {b : Space n} {c : Space N}

/-- The selected holomorphic ordinary coefficient represents its
retained pullback on a full complex neighborhood of the ordinary base. -/
theorem OrdinaryCoefficient.complex_pullback_of_germ {v : ComplexOrdinaryGerm b} {w : ComplexOrdinaryGerm c}
    (old : OrdinaryCoefficient n b v) (new : OrdinaryCoefficient N c w)
    (π : Space N →L[ℝ] Space n) (base : π c = b)
    (L : ComplexSpace N →L[ℂ] ComplexSpace n)
    (complexify : ∀ t : Space N, L (fun l => (t l : ℂ)) = fun l => (π t l : ℂ))
    (eq : w = ComplexOrdinaryGerm.pullback π (π.analyticAt _) base v) :
    new.value =ᶠ[𝓝 (fun l => (c l : ℂ))] old.value ∘ L := by
  have atBase : L (fun l => (c l : ℂ)) = fun l => (b l : ℂ) := by rw [complexify,base]
  apply holomorphic_eventuallyEq_of_real c new.value (old.value ∘ L)
    (new.analytic _ new.contains_germ)
    ((old.analytic _ old.contains_germ).comp_of_eq (L.analyticAt _) atBase)
  have real : (fun t : Space N => new.value (fun l => (t l : ℂ))) =ᶠ[𝓝 c]
      fun t => old.value (fun l => (π t l : ℂ)) := by
    apply Germ.coe_eq.mp
    change ((fun t : Space N => new.value (fun l => (t l : ℂ))) : Germ (𝓝 c) ℂ) = _
    rw [new.coefficient_germ,eq]
    change v.val.compTendsto π (base ▸ π.continuous.continuousAt) = _
    rw [← old.coefficient_germ,Germ.coe_compTendsto]
    rfl
  filter_upwards [real] with t ht
  change new.value (fun l => (t l : ℂ)) = old.value (L (fun l => (t l : ℂ)))
  rwa [complexify]

/-- The unknown derivatives of matched holomorphic ordinary functions
remain matched when the pullback fixes the entire unknown block. -/
theorem terminalUnknownJet_pullback {f : ComplexSpace (n+q) → ℂ} {g : ComplexSpace (N+q) → ℂ}
    {z : ComplexSpace (N+q)} (L : ComplexSpace (N+q) →L[ℂ] ComplexSpace (n+q))
    (σ : ComplexSpace N → ComplexSpace n)
    (append : ∀ t : ComplexSpace N, ∀ x : ComplexSpace q, L (Fin.append t x) = Fin.append (σ t) x)
    (hf : AnalyticAt ℂ f (L z)) (hg : AnalyticAt ℂ g z) (eq : g =ᶠ[𝓝 z] f ∘ L)
    (word : List (Fin q)) : terminalUnknownJet word g =ᶠ[𝓝 z] terminalUnknownJet word f ∘ L := by
  obtain ⟨U,old,openU,baseU⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨V,new,openV,baseV⟩ := mem_nhds_iff.mp (hg.eventually_analyticAt.and eq)
  have hU : AnalyticOnNhd ℂ f U := fun t ht => old ht
  have hV : AnalyticOnNhd ℂ g V := fun t ht => (new ht).1
  have cover : ∀ᶠ w in 𝓝 z, L w ∈ U := (openU.preimage L.continuous).mem_nhds baseU
  filter_upwards [cover,openV.mem_nhds baseV] with w hw hv
  let t : ComplexSpace N := fun l => w (Fin.castAdd q l)
  let x : ComplexSpace q := fun l => w (Fin.natAdd N l)
  have split : Fin.append t x = w := by
    funext l
    induction l using Fin.addCases <;> simp [t,x]
  have image : Fin.append (σ t) x = L w := by rw [← split,append]
  change terminalUnknownJet word g w = terminalUnknownJet word f (L w)
  rw [← split,append]
  rw [terminalUnknownJet_append openV hV word t x (split.symm ▸ hv),
    terminalUnknownJet_append openU hU word (σ t) x (image.symm ▸ hw)]
  apply (unknownWirtingerJet_eventuallyEq _ word).self_of_nhds
  have continuous : Continuous (fun v : ComplexSpace q => Fin.append t v) := by
    apply continuous_pi
    intro l
    induction l using Fin.addCases with
    | left r => simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : ComplexSpace q => t r))
    | right r => simpa only [Fin.append_right] using (continuous_apply r : Continuous (fun v : ComplexSpace q => v r))
  have inPre : x ∈ (fun v : ComplexSpace q => Fin.append t v) ⁻¹' V := by
    change Fin.append t x ∈ V
    rwa [split]
  filter_upwards [(openV.preimage continuous).mem_nhds inPre] with v h
  exact ((new h).2).trans (congrArg f (append t v))

/-- A terminal unknown jet of a zero ordinary germ vanishes near the
ordinary base, to every finite derivative order. -/
theorem terminalUnknownJet_zeroNear {f : ComplexSpace (n+q) → ℂ} {z : ComplexSpace (n+q)}
    (hf : AnalyticAt ℂ f z) (zero : f =ᶠ[𝓝 z] 0) (word : List (Fin q)) :
    terminalUnknownJet word f =ᶠ[𝓝 z] 0 := by
  have near := terminalUnknownJet_pullback (ContinuousLinearMap.id ℂ (ComplexSpace (n+q))) id
    (fun _ _ => rfl) (f := (0 : ComplexSpace (n+q) → ℂ)) (g := f)
    (analyticAt_const (v := (0 : ℂ))) hf zero word
  have zeroJet : terminalUnknownJet word (0 : ComplexSpace (n+q) → ℂ) = 0 := by
    unfold terminalUnknownJet
    clear near
    have h : jointUnknownWirtingerJet word (0 : ComplexSpace n × ComplexSpace q → ℂ) = 0 := by
      induction word with
      | nil => rfl
      | cons l word ih =>
        funext x
        simp [jointUnknownWirtingerJet,ih,fderiv_zero]
    change (fun z => jointUnknownWirtingerJet word (0 : ComplexSpace n × ComplexSpace q → ℂ)
      ((ordinaryGraphEquiv n 0 q).symm z)) = 0
    rw [h]
    rfl
  rw [zeroJet] at near
  exact near

#print axioms OrdinaryCoefficient.complex_pullback_of_germ
#print axioms terminalUnknownJet_pullback
#print axioms terminalUnknownJet_zeroNear

end Hilbert16.Blueprint
