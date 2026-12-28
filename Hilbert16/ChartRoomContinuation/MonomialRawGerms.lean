import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.PayloadRawGermCopies
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LateralMonomial
/-! # Local raw germs of current monomials in the chart frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
  {C : PacketCore (FlagLift F) F n b}

private theorem backgroundFunction_eq_chart
    (regular : FlagChartRegular E)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (sign : Bool) (band : Fin m) (i : Fin m) :
    C.background sign band i = flagFrameBackgroundRaw E regular i ⟨band.castSucc, 0⟩ := by
  rw [C.background_raw_identity, backgrounds]
  rfl

private theorem currentRoom_background_value {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (regular : FlagChartRegular E)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (i : Fin m) (x : ComplexSpace (n + k)) :
    (C.background sign band i).value (R.background i) x = E.background (complexOrdinaryPart x) i := by
  have evaluate {g : LiftedFunction (FlagLift F) (n + k)}
      (eq : g = flagFrameBackgroundRaw E regular i ⟨band.castSucc, 0⟩)
      (r : g.Representative) : g.value r x = E.background (complexOrdinaryPart x) i := by
    subst g
    simp [flagFrameBackgroundRaw]
  exact evaluate (backgroundFunction_eq_chart regular backgrounds sign band i) (R.background i)

private theorem currentRoom_scale_eq
    {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (regular : FlagChartRegular E)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) (hy : x ∈ S.domain) (i : Fin m) :
    Complex.exp ((C.logarithm sign band i).value (R.logarithm i) x) =
      Complex.exp ((C.logarithm sign' band' i).value (S.logarithm i) x) := by
  have first := R.flag_equations x hx
  have second := S.flag_equations x hy
  have bg : (fun i => (C.background sign band i).value (R.background i) x) =
      fun i => (C.background sign' band' i).value (S.background i) x := by
    funext l
    exact (currentRoom_background_value R regular backgrounds l x).trans
      (currentRoom_background_value S regular backgrounds l x).symm
  exact triangular_scales_unique
    (fun l => (C.logarithm sign band l).value (R.logarithm l) x)
    (fun l => (C.logarithm sign' band' l).value (S.logarithm l) x) _ _
    (fun l => (first.1 l).trans (second.1 l).symm) first.2 second.2 bg i

private theorem currentMonomial_same_germ
    {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (regular : FlagChartRegular E)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (γ : Space m) {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) (hy : x ∈ S.domain) :
    R.monomialValue γ =ᶠ[𝓝 x] S.monomialValue γ := by
  filter_upwards [R.domain_open.mem_nhds hx, S.domain_open.mem_nhds hy] with y hR hS
  have scales := currentRoom_scale_eq R S regular backgrounds hR hS
  unfold CurrentRoom.monomialValue
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => (γ i : ℂ) * t) (scales i)

private theorem currentRoom_at_chartMark
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (sign : Bool) (band : Fin m) (mark : FlagLift F) (x : ComplexSpace (n + k))
    (inside : x ∈ flagLogDomain E mark) :
    ∃ R : CurrentRoom C sign band, R.lift = mark ∧ x ∈ R.domain := by
  have log (i : Fin m) : Nonempty (RepresentativeAt (C.logarithm sign band i) mark x) := by
    rw [logs]
    exact ⟨⟨mark, inside, rfl⟩⟩
  have bg (i : Fin m) : Nonempty (RepresentativeAt (C.background sign band i) mark x) := by
    rw [backgroundFunction_eq_chart regular backgrounds]
    exact ⟨⟨mark, inside.2, rfl⟩⟩
  let R : CurrentRoom C sign band :=
    ⟨mark, fun i => (log i).some.representative, fun i => (bg i).some.representative,
      fun i => (log i).some.same_lift, fun i => (bg i).some.same_lift⟩
  exact ⟨R, rfl, (R.mem_domain x).2 ⟨fun i => (log i).some.contains,
    fun i => (bg i).some.contains⟩⟩

/-- At a point in the new chart mark's domain, a current band monomial can
keep the old ambient germ. The chart backgrounds and triangular scales
agree on the common open domain. Source: `04-calculus.tex:141–158,223–241,315–354`. -/
theorem bandMonomial_rawGermCopiesAt_of_chart
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (sign : Bool) (band : Fin m) (γ : Space m) (oldMark newMark : FlagLift F)
    (x : ComplexSpace (n + k)) (inside : x ∈ flagLogDomain E newMark) :
    RawGermCopiesAt (bandMonomial C sign band γ) oldMark newMark x := by
  intro old
  obtain ⟨next, mark, member⟩ :=
    currentRoom_at_chartMark regular logs backgrounds sign band newMark x inside
  exact ⟨⟨next, member, mark⟩,
    currentMonomial_same_germ old.representative next regular backgrounds γ old.contains member⟩

/-- The first-band raw monomial has the same ambient germ at any new chart
mark containing the independent input. Source: `04-calculus.tex:141–158,223–241,315–354`. -/
theorem symmetricMonomial_rawGermCopiesAt_of_chart
    (regular : FlagChartRegular E)
    (logs : C.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (backgrounds : C.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (γ : Space m) (oldMark newMark : FlagLift F)
    (x : ComplexSpace (n + k)) (inside : x ∈ flagLogDomain E newMark) :
    RawGermCopiesAt (symmetricMonomial C γ) oldMark newMark x := by
  intro old
  obtain ⟨next, mark, member⟩ :=
    currentRoom_at_chartMark regular logs backgrounds old.representative.1 C.firstBand
      newMark x inside
  exact ⟨⟨⟨old.representative.1, next⟩, member, mark⟩,
    currentMonomial_same_germ old.representative.2 next regular backgrounds γ old.contains member⟩

#print axioms bandMonomial_rawGermCopiesAt_of_chart
#print axioms symmetricMonomial_rawGermCopiesAt_of_chart

end Hilbert16.FramePolynomial.ChartRoomAssembly
