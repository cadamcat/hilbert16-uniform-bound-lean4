import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained signed arrays under simultaneous ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- Read the endpoint of the actual calculated move and its sampled sequence.
Source: `05-elimination.tex:43–58,254–269`. -/
def Endpoint.afterMove (E : Endpoint source) {l : ℕ} {c : Space l} (M : Move E.b c)
    (ok : (M.calculate E.slots).isSome)
    (samples : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point)) : Endpoint source :=
  (E.history.chain.move M ok samples).endpoint

theorem Endpoint.first_afterMove (E : Endpoint source) {l : ℕ} {c : Space l} (M : Move E.b c)
    (ok : (M.calculate E.slots).isSome)
    (samples : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point)) :
    (E.afterMove M ok samples).first = E.first := by
  have path : (E.afterMove M ok samples).path = Position.append E E.path M.instruction (M.input E.k) id := by
    cases E
    rfl
  unfold Endpoint.first
  rw [path]
  cases E.path <;> rfl

namespace Retention

variable {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)

/-- The two moves keep the index maps of the scales and free inputs. The supplied
ordinary index map belongs to the new pair of ordinary coordinate spaces.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269`. -/
def moved : Retention (E.afterMove M old oldSamples) (D.afterMove N new newSamples) where
  node := p.node
  free := p.free
  ordinary := ordinary
  slot := p.slot
  zero := p.zero
  base := base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- Signed coefficient transport commutes with the two calculated moves whenever their
ordinary maps agree on retained inputs. Both sets of coefficient germs are read from the
actual results of `Move.calculate`. Source: `04-calculus.tex:1121–1133`;
`05-elimination.tex:254–269,723–748`. -/
theorem moved_arrays {i : Fin (E.d + 1)} (retained : p.arrays i)
    (continuous : Tendsto N.ordinary (𝓝 c') (𝓝 D.b))
    (commutes : ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) ordinary x)) :
    (p.moved M N old new oldSamples newSamples ordinary base).arrays i := by
  have oldGerm := (((M.calculate E.slots).get old).property.2 i).2.2.2.2.2.2.2.2.2.1
  have newGerm := (((N.calculate D.slots).get new).property.2 (p.slot i)).2.2.2.2.2.2.2.2.2.1
  let project : Space l' →L[ℝ] Space l := coordinateSelector ordinary
  have atBase : project c' = c := funext base
  have projectLimit : Tendsto project (𝓝 c') (𝓝 c) := atBase ▸ project.continuous.continuousAt
  constructor
  · intro sign γ
    let ν := exponentOfCoordinates E.m γ
    let μ := exponentOfCoordinates D.m (extendScaleCoefficient p.node γ)
    let f : Germ (𝓝 E.b) ℂ := ((E.slots i).core.tree.array sign).coeff ν
    let g : Germ (𝓝 D.b) ℂ := ((D.slots (p.slot i)).core.tree.array sign).coeff μ
    let f' : Germ (𝓝 c) ℂ := ((M.slots E.slots old i).core.tree.array sign).coeff ν
    let g' : Germ (𝓝 c') ℂ := ((N.slots D.slots new (p.slot i)).core.tree.array sign).coeff μ
    have lifted : Quotient.out g =ᶠ[𝓝 D.b] Quotient.out f ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans (retained.1 sign γ))
    have changed : Quotient.out f' =ᶠ[𝓝 c] Quotient.out f ∘ M.ordinary :=
      Germ.coe_eq.mp ((Quotient.out_eq f').trans (oldGerm sign ν))
    change g' = ((Quotient.out f' ∘ project : Space l' → ℂ) : Germ (𝓝 c') ℂ)
    rw [show g' = ((Quotient.out g ∘ N.ordinary : Space l' → ℂ) : Germ (𝓝 c') ℂ) from newGerm sign μ]
    apply Germ.coe_eq.mpr
    filter_upwards [continuous.eventually lifted, projectLimit.eventually changed] with x h h'
    simp only [Function.comp_apply] at h h' ⊢
    exact h.trans ((congrArg (Quotient.out f) (commutes x)).trans h'.symm)
  · intro sign γ j inserted nonzero
    let μ := exponentOfCoordinates D.m γ
    let g : Germ (𝓝 D.b) ℂ := ((D.slots (p.slot i)).core.tree.array sign).coeff μ
    have zero : g = 0 := congrArg Subtype.val (retained.2 sign γ j inserted nonzero)
    have near : Quotient.out g =ᶠ[𝓝 D.b] (0 : Space D.n → ℂ) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans zero)
    apply Subtype.ext
    change (((N.slots D.slots new (p.slot i)).core.tree.array sign).coeff μ : Germ (𝓝 c') ℂ) = 0
    exact (newGerm sign μ).trans (Germ.coe_eq.mpr (continuous.eventually near))

end Retention

#print axioms Retention.moved_arrays

end Hilbert16.CleanRoom
