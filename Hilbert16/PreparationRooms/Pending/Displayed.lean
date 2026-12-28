import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.PreparationRooms.Kept
import Hilbert16.PreparationRooms.Pending.DisplayedRoomUseGuard
import Hilbert16.Retest.FormalArray
/-! # Fitted-room retention by the displayed monomial preparation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The minimum of a list of radii, against a fixed base, lies below the base. -/
private theorem displayedRadius_foldr_le_base {α : Type} (f : α → ℝ) (base : ℝ) :
    ∀ L : List α, (L.map f).foldr min base ≤ base
  | [] => le_rfl
  | _ :: L => by
      rw [List.map_cons, List.foldr_cons]
      exact (min_le_right _ _).trans (displayedRadius_foldr_le_base f base L)

/-- The minimum of a list of radii lies below each listed radius. -/
private theorem displayedRadius_foldr_le_of_mem {α : Type} (f : α → ℝ) (base : ℝ) (a : α) :
    ∀ L : List α, a ∈ L → (L.map f).foldr min base ≤ f a
  | [], h => by cases h
  | u :: L, h => by
      rw [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (displayedRadius_foldr_le_of_mem f base a L hmem)

/-- A distance strictly below the base and below every listed radius is strictly
below their finite minimum. -/
private theorem dist_lt_foldr_min {α : Type} {c : ComplexSpace n} (f : α → ℝ) (base : ℝ)
    {z : ComplexSpace n} :
    ∀ L : List α, dist z c < base → (∀ a ∈ L, dist z c < f a) →
      dist z c < (L.map f).foldr min base
  | [], hbase, _ => by
      simpa using hbase
  | a :: L, hbase, hf => by
      rw [List.map_cons, List.foldr_cons]
      exact lt_min (hf a List.mem_cons_self)
        (dist_lt_foldr_min f base L hbase fun b hb => hf b (List.mem_cons_of_mem _ hb))

/-- The same strict bound with every radius doubled. Doubling passes inside the
minimum because the factor two is nonnegative. -/
private theorem dist_lt_two_mul_foldr_min {α : Type} {c : ComplexSpace n} (f : α → ℝ) (base : ℝ)
    {z : ComplexSpace n} :
    ∀ L : List α, dist z c < 2 * base → (∀ a ∈ L, dist z c < 2 * f a) →
      dist z c < 2 * (L.map f).foldr min base
  | [], hbase, _ => by
      simpa using hbase
  | a :: L, hbase, hf => by
      rw [List.map_cons, List.foldr_cons, mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      exact lt_min (hf a List.mem_cons_self)
        (dist_lt_two_mul_foldr_min f base L hbase fun b hb => hf b (List.mem_cons_of_mem _ hb))

/-- Each generated-use radius is positive: its terminal domain is an open
neighbourhood of the germ, and the radius is a quarter of the canonical radius. -/
private theorem displayedUseRadius_pos (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    0 < displayedUseRadius F C γ scaleCoeff scaleRep u := by
  unfold displayedUseRadius
  exact div_pos (canonicalRadius_pos
      (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
      (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u))
    (by norm_num)

/-- A room use of `L` absent from `K` has its cut ball around the closure of the
fitted larger box. The overlay keeps `K`'s items and `O`'s room, so the new-item
clause of the supplied fit applies to the ball named by `displayedRoomUse_newItemDomain`. -/
private theorem displayedNewRoomUse_closure_subset (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep) (K.overlay O) L)
    {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff L)
    (hnew : u ∉ displayedRoomUses F C γ scaleCoeff K) :
    closure O.ordinary.larger ⊆
      Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u) := by
  unfold OrdinaryRoomFits at hfit
  have hsub := hfit.2.2 (displayedUseBall F C γ scaleCoeff scaleRep u)
    (displayedRoomUse_newItemDomain F C γ scaleCoeff scaleRep K L hu hnew)
  rw [displayedUseBall] at hsub
  change closure O.ordinary.larger ⊆
    Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u) at hsub
  exact hsub

/- Proof sketch. Fix K,L,O in the kept-room clause. Both prepared rooms are
ordinaryRoomCut by displayedRequestRadius: the minimum of the same fixed
original-domain radius and the fixed radii of displayedRoomUses of the
request. For a room use of L already present at K, the bound for the old
finite minimum and (prepare K).Refines O retain the needed ball membership.
For a new room use, displayedRoomUse_newItemDomain and the last conjunct of
the supplied fit put closure O.ordinary.larger inside its listed cut ball;
overlay keeps K's items and O's room. Thus both boxes of O lie in that ball,
using subset_closure and O.ordinary.closure_inside for the smaller box.
The fixed radius is handled by the old minimum. A finite induction on the
new radius list gives the strict bound for its minimum, for the smaller
box with multiplier one and the larger box with multiplier two. For a new
radius, positivity enlarges its ball to the doubled ball. Combine these
ball memberships with the given two containments in L's input room.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,315–354.
Constants: the existing per-generated-use radii, fixed before requests. -/
/-- The actual displayed preparation retains a supplied fitted room inside
the later input room.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,315–354. -/
theorem displayedPrepare_keepsIn (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparationKeepsFittedRoomsIn (displayedCore F C γ scaleCoeff scaleRep)
      (displayedSourceRequest F C γ scaleCoeff scaleRep) := by
  intro K L O _hKL hsmall hlarge hfit href
  unfold PacketRequest.Refines at href
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOs, hOl, _⟩ := href
  set radius := displayedUseRadius F C γ scaleCoeff scaleRep
  set base := canonicalRadius b (displayedFixedRoomSet C) / 4
  set center := fun j => (b j : ℂ)
  set ρK := displayedRequestRadius F C γ scaleCoeff scaleRep K
  have hρKbase : ρK ≤ base := by
    simpa [ρK, displayedRequestRadius, radius, base] using
      displayedRadius_foldr_le_base radius base (displayedRoomUses F C γ scaleCoeff K)
  have hsmallK : O.ordinary.smaller ⊆ Metric.ball center ρK := by
    intro z hz
    have hzcut : z ∈ K.ordinary.smaller ∩ Metric.ball center ρK := by
      simpa [displayedSourceRequest, displayedSourceRoom, ordinaryRoomCut, center, ρK] using hOs hz
    exact hzcut.2
  have hlargeK : O.ordinary.larger ⊆ Metric.ball center (2 * ρK) := by
    intro z hz
    have hzcut : z ∈ K.ordinary.larger ∩ Metric.ball center (2 * ρK) := by
      simpa [displayedSourceRequest, displayedSourceRoom, ordinaryRoomCut, center, ρK] using hOl hz
    exact hzcut.2
  constructor
  · intro z hz
    have hdistK : dist z center < ρK := Metric.mem_ball.mp (hsmallK hz)
    have hball : dist z center < displayedRequestRadius F C γ scaleCoeff scaleRep L := by
      unfold displayedRequestRadius
      refine dist_lt_foldr_min radius base (displayedRoomUses F C γ scaleCoeff L)
        (lt_of_lt_of_le hdistK hρKbase) ?_
      intro u hu
      rcases Classical.em (u ∈ displayedRoomUses F C γ scaleCoeff K) with huK | huK
      · exact lt_of_lt_of_le hdistK (by
          simpa [ρK, displayedRequestRadius, radius, base] using
            displayedRadius_foldr_le_of_mem radius base u
              (displayedRoomUses F C γ scaleCoeff K) huK)
      · exact Metric.mem_ball.mp
          ((displayedNewRoomUse_closure_subset F C γ scaleCoeff scaleRep K L O hfit hu huK)
            (subset_closure (O.ordinary.closure_inside (subset_closure hz))))
    have hmem : z ∈ L.ordinary.smaller ∩ Metric.ball center
        (displayedRequestRadius F C γ scaleCoeff scaleRep L) :=
      ⟨hsmall hz, Metric.mem_ball.mpr hball⟩
    simpa [displayedSourceRequest, displayedSourceRoom, ordinaryRoomCut, center] using hmem
  · intro z hz
    have hdistK : dist z center < 2 * ρK := Metric.mem_ball.mp (hlargeK hz)
    have hball : dist z center < 2 * displayedRequestRadius F C γ scaleCoeff scaleRep L := by
      unfold displayedRequestRadius
      refine dist_lt_two_mul_foldr_min radius base (displayedRoomUses F C γ scaleCoeff L)
        (lt_of_lt_of_le hdistK (mul_le_mul_of_nonneg_left hρKbase zero_le_two)) ?_
      intro u hu
      rcases Classical.em (u ∈ displayedRoomUses F C γ scaleCoeff K) with huK | huK
      · have hle : ρK ≤ radius u := by
          simpa [ρK, displayedRequestRadius, radius, base] using
            displayedRadius_foldr_le_of_mem radius base u
              (displayedRoomUses F C γ scaleCoeff K) huK
        exact lt_of_lt_of_le hdistK (mul_le_mul_of_nonneg_left hle zero_le_two)
      · have hdistu : dist z center < radius u :=
          Metric.mem_ball.mp
            ((displayedNewRoomUse_closure_subset F C γ scaleCoeff scaleRep K L O hfit hu huK)
              (subset_closure hz))
        have hpos : 0 < radius u := displayedUseRadius_pos F C γ scaleCoeff scaleRep u
        exact lt_of_lt_of_le hdistu (by linarith)
    have hmem : z ∈ L.ordinary.larger ∩ Metric.ball center
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep L) :=
      ⟨hlarge hz, Metric.mem_ball.mpr hball⟩
    simpa [displayedSourceRequest, displayedSourceRoom, ordinaryRoomCut, center] using hmem

end Hilbert16.ExponentialMonomial
