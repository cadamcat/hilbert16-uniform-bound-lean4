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
import Hilbert16.ChartRoomContinuation.DisplayedMonomialRawGerms
import Hilbert16.ChartRoomContinuation.MonomialRawGerms
import Hilbert16.ChartRoomContinuation.PayloadRawGermCopies
import Hilbert16.ChartRoomContinuation.RawValuesOnOverlaps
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
/-! # Agreement on overlaps of displayed monomial representatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers
  Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
  {C : PacketCore (FlagLift F) F n b}

private theorem currentRoom_logDomain
    {sign : Bool} {band : Fin m} (R : CurrentRoom C sign band)
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    {x : ComplexSpace (n + k)} (inside : x ∈ R.domain) :
    x ∈ flagLogDomain E R.lift := by
  have represented : Nonempty (RepresentativeAt (C.logarithm sign band C.firstBand) R.lift x) :=
    ⟨R.logarithmAt x inside C.firstBand⟩
  rw [logs] at represented
  obtain ⟨r⟩ := represented
  have eq : r.representative = R.lift := r.same_lift
  exact eq ▸ r.contains

private theorem eq_of_rawGermCopiesAt
    {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {oldMark newMark : Tag} {x : ComplexSpace d}
    (copies : RawGermCopiesAt g oldMark newMark x)
    (r : RepresentativeAt g oldMark x) (q : RepresentativeAt g newMark x) :
    g.value r.representative x = g.value q.representative x := by
  obtain ⟨r', h⟩ := copies r
  exact h.eq_of_nhds.trans (g.overlap _ _ (r'.same_lift.trans q.same_lift.symm)
    ⟨r'.contains, q.contains⟩)

/-- The displayed monomial's raw formulas agree on the common domains of
their representatives, including when those representatives have different
chart marks. Source: `04-calculus.tex:141–158,223–241,315–354`. -/
theorem displayedCore_rawValuesAgree
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (γ : Space m) (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i)) :
    ∀ sign α, RawValuesAgreeOnOverlaps ((displayedCore F C γ coeff rep).raw sign α) := by
  intro sign α
  change RawValuesAgreeOnOverlaps (displayedRaw F C γ coeff rep sign α)
  unfold displayedRaw
  cases displayedSpec γ α with
  | root _ =>
    intro r q x hx
    have copies := symmetricMonomial_rawGermCopiesAt_of_chart regular logs backgrounds
      γ r.2.lift q.2.lift x (currentRoom_logDomain q.2 regular logs hx.2)
    exact eq_of_rawGermCopiesAt copies ⟨r, hx.1, rfl⟩ ⟨q, hx.2, rfl⟩
  | leaf _ =>
    intro r q x hx
    rfl
  | tail _ hm _ =>
    intro r q x hx
    have copies := bandMonomial_rawGermCopiesAt_of_chart regular logs backgrounds sign
      (labelBand α hm) (tailExponent γ (labelBand α hm)) r.lift q.lift x
      (currentRoom_logDomain q regular logs hx.2)
    exact eq_of_rawGermCopiesAt copies ⟨r, hx.1, rfl⟩ ⟨q, hx.2, rfl⟩
  | offPath _ hm _ =>
    intro r q x hx
    have domain := (q.mem_domain x).1 hx.2
    have copies := taylorLifted_rawGermCopiesAt_of_chart regular logs backgrounds sign
      (labelBand α hm) (labelTerms C γ sign α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2)
      r.room.lift q.room.lift x
      (currentRoom_logDomain q.room regular logs domain.1)
    exact eq_of_rawGermCopiesAt copies ⟨r, hx.1, rfl⟩ ⟨q, hx.2, rfl⟩

#print axioms displayedCore_rawValuesAgree

end Hilbert16.FramePolynomial.ChartRoomAssembly
