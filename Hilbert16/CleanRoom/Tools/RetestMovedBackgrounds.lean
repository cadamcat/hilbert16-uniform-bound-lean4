import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained background arrays of simultaneous ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)

local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

/-- The same commuting ordinary square which transports a stored scalar
also transports every actual retained dependent background array. -/
theorem moved_backgroundSeries (retained : p.BackgroundSeries)
    (continuous : Tendsto N.ordinary (𝓝 c') (𝓝 D.b))
    (commutes : ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) ordinary x)) : (out).BackgroundSeries := by
  intro i dep sign
  have oldGerm := (((M.calculate E.slots).get old).property.2 0).2.2.2.2.2.2.2.2.2.2.1 i
  have newGerm := (((N.calculate D.slots).get new).property.2 0).2.2.2.2.2.2.2.2.2.2.1 (p.node i)
  have series := retained i dep sign
  let project : Space l' →L[ℝ] Space l := coordinateSelector ordinary
  have atBase : project c' = c := funext base
  have projectLimit : Tendsto project (𝓝 c') (𝓝 c) := atBase ▸ project.continuous.continuousAt
  apply HahnSeries.ext
  funext μ
  by_cases kept : μ ∈ range (raiseExponent p.node)
  · obtain ⟨ν,rfl⟩ := kept
    have read := congrArg (fun z => z.coeff (raiseExponent p.node ν)) series
    rw [p.reindexSeries_retained] at read
    change ((D.field.core.backgroundAtlas (p.node i)).tree.array sign).coeff (raiseExponent p.node ν) =
      p.coefficientPullback (((E.field.core.backgroundAtlas i).tree.array sign).coeff ν) at read
    -- Pull back the old and new representatives through the actual moves.
    let f : Germ (𝓝 E.b) ℂ := ((E.field.core.backgroundAtlas i).tree.array sign).coeff ν
    let g : Germ (𝓝 D.b) ℂ := ((D.field.core.backgroundAtlas (p.node i)).tree.array sign).coeff (raiseExponent p.node ν)
    let f' : Germ (𝓝 c) ℂ := (((M.slots E.slots old 0).core.backgroundAtlas i).tree.array sign).coeff ν
    let g' : Germ (𝓝 c') ℂ := (((N.slots D.slots new 0).core.backgroundAtlas (p.node i)).tree.array sign).coeff (raiseExponent p.node ν)
    have rg : g = ((Quotient.out f ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary)) : Germ (𝓝 D.b) ℂ) := by
      change g = _
      rw [show g = (p.coefficientPullback (((E.field.core.backgroundAtlas i).tree.array sign).coeff ν)).val from congrArg Subtype.val read,
        p.coefficientPullback_val]
    have lifted : Quotient.out g =ᶠ[𝓝 D.b] Quotient.out f ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans rg)
    have changed : Quotient.out f' =ᶠ[𝓝 c] Quotient.out f ∘ M.ordinary :=
      Germ.coe_eq.mp ((Quotient.out_eq f').trans (oldGerm sign ν))
    erw [(out).reindexSeries_retained]
    apply Subtype.ext
    rw [(out).coefficientPullback_val]
    change g' = ((Quotient.out f' ∘ project : Space l' → ℂ) : Germ (𝓝 c') ℂ)
    rw [show g' = ((Quotient.out g ∘ N.ordinary : Space l' → ℂ) : Germ (𝓝 c') ℂ) from newGerm sign _]
    apply Germ.coe_eq.mpr
    filter_upwards [continuous.eventually lifted,projectLimit.eventually changed] with x h h'
    exact h.trans ((congrArg (Quotient.out f) (commutes x)).trans h'.symm)
  · rw [(out).reindexSeries_new _ kept]
    have read := congrArg (fun z => z.coeff μ) series
    rw [p.reindexSeries_new _ kept] at read
    change ((D.field.core.backgroundAtlas (p.node i)).tree.array sign).coeff μ = 0 at read
    let g : Germ (𝓝 D.b) ℂ := ((D.field.core.backgroundAtlas (p.node i)).tree.array sign).coeff μ
    have zero : g = 0 := congrArg Subtype.val read
    have near : Quotient.out g =ᶠ[𝓝 D.b] (0 : Space D.n → ℂ) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans zero)
    apply Subtype.ext
    change ((((N.slots D.slots new 0).core.backgroundAtlas (p.node i)).tree.array sign).coeff μ).val = 0
    exact (newGerm sign μ).trans (Germ.coe_eq.mpr (continuous.eventually near))

#print axioms moved_backgroundSeries

end Hilbert16.CleanRoom.Retention
