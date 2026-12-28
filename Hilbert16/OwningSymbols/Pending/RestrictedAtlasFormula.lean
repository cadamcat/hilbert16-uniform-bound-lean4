import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Local formulas of the restricted background atlas

Source: 04-calculus.tex:93–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport a local packet formula along an identity of lifted functions. -/
private lemma localPacketFormula_congr {C : PacketCore Tag F n b}
    {g g' : LiftedFunction Tag (n + k)} (h : g = g') {f : PacketFormula C}
    (hf : LocalPacketFormula C g' f) : LocalPacketFormula C g f := by
  cases h
  exact hf

/-- A background raw is locally given by its own atom, at any representative. -/
private lemma backgroundRaw_localPacketFormula (C : PacketCore Tag F n b) (l : Fin m)
    (sign : Bool) (α : PacketLabel m) :
    LocalPacketFormula C ((C.backgroundAtlas l).raw sign α)
      (.atom (.backgroundRaw l sign α)) := by
  refine ⟨fun r x hx => ?_⟩
  refine ⟨((C.backgroundAtlas l).raw sign α).domain r,
    fun _ => ((C.backgroundAtlas l).raw sign α).value r,
    ((C.backgroundAtlas l).raw sign α).domain_open r, hx, fun _ hy => hy, ?_, ?_, ?_⟩
  · intro a ha
    simp only [PacketFormula.atoms, List.mem_singleton] at ha
    subst ha
    exact ⟨r, rfl, fun _ hy => hy, fun _ _ => rfl⟩
  · intro y hy
    trivial
  · intro y hy
    rfl

/-- A lifted function with zero values is locally given by the zero formula. -/
private lemma constant_zero_localPacketFormula (C : PacketCore Tag F n b)
    (g : LiftedFunction Tag (n + k)) (hzero : ∀ r x, g.value r x = 0) :
    LocalPacketFormula C g (.constant 0) := by
  refine ⟨fun r x hx => ?_⟩
  refine ⟨g.domain r, fun _ _ => 0, g.domain_open r, hx, fun _ hy => hy, ?_, ?_, ?_⟩
  · intro a ha
    simp only [PacketFormula.atoms, List.not_mem_nil] at ha
  · intro y hy
    trivial
  · intro y hy
    exact hzero r y

/-- Every raw of the restricted background atlas is a local packet formula.
Source: 04-calculus.tex:93–109,141–158. -/
theorem restrictedAtlas_formula (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    ∀ sign α, ∃ f : PacketFormula C, LocalPacketFormula C ((restrictedAtlas C l p π).raw sign α) f := by
  intro sign α
  by_cases h : UnderPrefix p π α
  · refine ⟨.atom (.backgroundRaw l sign α), ?_⟩
    exact localPacketFormula_congr ((restrictedAtlas_spec C l p π).1 sign α h)
      (backgroundRaw_localPacketFormula C l sign α)
  · refine ⟨.constant 0, ?_⟩
    exact constant_zero_localPacketFormula C _
      (fun r x => ((restrictedAtlas_spec C l p π).2.1 sign α h).2 r x)

end Hilbert16.OwningSymbols
