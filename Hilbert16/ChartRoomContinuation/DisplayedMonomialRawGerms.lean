import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.MonomialRawGerms
import Hilbert16.ChartRoomContinuation.PayloadRawGermCopies
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.Retest.FormalArray
/-! # Local raw germs of displayed monomial packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers
  Hilbert16.ExponentialMonomial
open scoped Topology

open private currentRoom_at_chartMark currentRoom_background_value currentRoom_scale_eq from
  Hilbert16.ChartRoomContinuation.MonomialRawGerms

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
  {C : PacketCore (FlagLift F) F n b}

/-- At a chart mark containing the input, the Taylor terms in a raw
coefficient use the same local background factors and scales.
Source: `04-calculus.tex:141–158,223–241,315–354`. -/
theorem taylorLifted_rawGermCopiesAt_of_chart
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val))
    (oldMark newMark : FlagLift F) (x : ComplexSpace (n + k))
    (inside : x ∈ flagLogDomain E newMark) :
    RawGermCopiesAt (taylorLifted C sign band terms) oldMark newMark x := by
  intro old
  let R : TaylorRoom C sign band terms := old.representative
  obtain ⟨room, mark, member⟩ :=
    currentRoom_at_chartMark regular logs backgrounds sign band newMark x inside
  have factor (f : termFactors terms) :
      Nonempty (RepresentativeAt ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩)
        newMark x) := by
    rw [backgrounds]
    exact ⟨⟨newMark, inside.2, rfl⟩⟩
  let S : TaylorRoom C sign band terms :=
    ⟨room, fun f => (factor f).some.representative,
      fun f => (factor f).some.same_lift.trans mark.symm⟩
  have hR : x ∈ R.domain := old.contains
  have hS : x ∈ S.domain := (S.mem_domain x).2 ⟨member, fun f => (factor f).some.contains⟩
  refine ⟨⟨S, hS, mark⟩, ?_⟩
  change R.value =ᶠ[𝓝 x] S.value
  filter_upwards [R.domain_open.mem_nhds hR, S.domain_open.mem_nhds hS] with y hyR hyS
  have factors (f : termFactors terms) : R.factorValue y f = S.factorValue y f := by
    have same {g : LiftedFunction (FlagLift F) (n + k)}
        (eq : g = flagFrameBackgroundRaw E regular f.1.1 ⟨band.castSucc, f.1.2⟩)
        (r s : g.Representative) : g.value r y = g.value s y := by
      subst g
      rfl
    exact same (by rw [backgrounds]; rfl) (R.factor f) (S.factor f)
  have bg (i : Fin m) :=
    (currentRoom_background_value R.room regular backgrounds i y).trans
      (currentRoom_background_value S.room regular backgrounds i y).symm
  have scales := currentRoom_scale_eq R.room S.room regular backgrounds
    ((R.mem_domain y).mp hyR).1 ((S.mem_domain y).mp hyS).1
  simp only [TaylorRoom.value, TaylorRoom.termValue, factors, bg, scales]

/-- Every label of a displayed monomial has a local germ at a new chart
mark containing its input. Terminal labels require only the ordinary
representative that is already present at the input.
Source: `04-calculus.tex:90–109,141–158,223–241,315–354`. -/
theorem displayedMonomial_rawGermCopiesAt_of_chart
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (γ : Space m) (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i))
    (oldMark newMark : FlagLift F) (x : ComplexSpace (n + k))
    (inside : x ∈ flagLogDomain E newMark) (sign : Bool) (α : PacketLabel m) :
    RawGermCopiesAt ((displayedCore F C γ coeff rep).raw sign α) oldMark newMark x := by
  change RawGermCopiesAt (displayedRaw F C γ coeff rep sign α) oldMark newMark x
  unfold displayedRaw
  cases displayedSpec γ α with
  | root _ =>
    exact symmetricMonomial_rawGermCopiesAt_of_chart regular logs backgrounds γ oldMark newMark x inside
  | leaf _ =>
    intro old
    exact ⟨⟨newMark, old.contains, rfl⟩, Filter.EventuallyEq.rfl⟩
  | tail _ hm _ =>
    exact bandMonomial_rawGermCopiesAt_of_chart regular logs backgrounds sign (labelBand α hm)
      (tailExponent γ (labelBand α hm)) oldMark newMark x inside
  | offPath _ hm _ =>
    exact taylorLifted_rawGermCopiesAt_of_chart regular logs backgrounds sign (labelBand α hm)
      _ oldMark newMark x inside

#print axioms taylorLifted_rawGermCopiesAt_of_chart
#print axioms displayedMonomial_rawGermCopiesAt_of_chart

end Hilbert16.FramePolynomial.ChartRoomAssembly
