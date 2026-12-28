import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The real square read in one room up to each order

An angular law whose estimates keep one room for each bound of the orders, over a served chart with one neighbourhood
for every request, reads its scalar over whole far regions, for each bound of the orders, in one neighbourhood for every
request which keeps the labels and has its orders below the bound. The equations of a square read so give the estimates
of the real square, for each bound of the orders, in one neighbourhood for every order up to the bound; only the bounds
and the far thresholds depend on the order.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,197–241,494–605,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth CoreSquare
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {C₀ : PacketCore T₀ F n₀ b₀}

/-- The far reads of a scalar at the requests which keep the labels of a base request: for each bound of the orders, in
one neighbourhood at every such request with its orders and words below the bound.
Source: `04-calculus.tex:34–77,197–241,494–605,675–687`. -/
def AtlasFarReadsFrom (D : PacketCore Tag F n b) (K : PacketAtlas Tag F n b) (R₀ : PacketRequest m n k b) : Prop :=
  ∀ orders : ℕ, ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ R : PacketRequest m n k b, KeepsLabels R₀ R →
    R.OrdersBelow orders → OrdinaryRequirementsAtGerm R → ∃ M : ℝ, 0 < M ∧ FarReadsIn D K R N M

/-- An angular law with one room for each bound of the orders, over a chart with the room service, reads its scalar,
for each bound of the orders, in one neighbourhood at every request which keeps the labels of a base request and has its
orders below the bound.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,197–241,494–605,663–694`. -/
theorem AngularRoomLaw.farReadsFrom {C K : PacketCore Tag F n b} {V : ServedChart C} (law : AngularRoomLaw V K)
    {near : Set (ComplexSpace n)} (service : RoomService V near) (anchors : PacketRegimeWitness C₀) {T₀ : ℝ}
    (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ V.chart.freeDomain) (background : K.background = V.chart.background)
    (logarithm : K.logarithm = V.chart.logarithm) (R₀ : PacketRequest m n k b) (germ₀ : OrdinaryRequirementsAtGerm R₀) :
    AtlasFarReadsFrom V.chart K.toPacketAtlas R₀ := by
  obtain ⟨D, continuation, carrier, ⟨_, _, _, full, _⟩, rooms⟩ := law
  intro orders
  obtain ⟨room, roomOpen, roomContains, bound, _, _, answer⟩ := rooms R₀.withoutJoins germ₀ orders
  obtain ⟨box, N, compact, fit, opened, inside, strips⟩ := exists_pointStrips_slow b
    (service.neighbourhood.opened.inter roomOpen) ⟨service.neighbourhood.contains, roomContains⟩
  refine ⟨N, opened, inside, fun R raises ordersR germ => ?_⟩
  -- the request is read without retained joins and with its angles lowered below the ceiling of the service at the
  -- bound of the working orders: the reads see only its words
  let R' := R.lowered (service.ceiling bound) (service.ceiling_positive bound)
  obtain ⟨demand, prepared, cut, kept, working, asked⟩ := answer R' (raises.lowered _ _) ordersR
    (fun j hj => absurd hj (Finset.notMem_empty j)) (gapTransitionsAtJoins_of_empty rfl)
  obtain ⟨into, -, reads⟩ := bandReads_of_admittedAnswerAll full asked
  have below (j : Fin m) : (D.plan prepared).working.maximumJoinEpsilon j ≤ service.ceiling bound j :=
    (into.2.2.2.2.2.1 j).trans (min_le_right _ _)
  let reference := (D.plan prepared).working.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
  obtain ⟨jets, gap, gap0, families⟩ :=
    service.realRays anchors bound reference working.1 working.2.1 below
  have quarter : 0 < (D.plan prepared).working.backstep / 4 := by
    linarith [(D.plan prepared).working.backstep_positive]
  obtain ⟨M, positive, lowered⟩ := farReads_of_along (farSequenceReads_at (mark := V.mark) (power := V.power) anchors
    nonneg wide background logarithm R' D prepared carrier reads gap0 families compact
    (fun x hx => ⟨(fit hx).1, kept (fit hx).2⟩) (strips _ quarter))
  refine ⟨M, positive, fun weight ε small => ?_⟩
  obtain ⟨T, nonnegT, read⟩ := lowered weight ε small
  refine ⟨T, nonnegT, fun v hv p hp sign => ?_⟩
  obtain ⟨r, held⟩ := read v hv p hp sign
  exact ⟨r, held.ordinary, held.close, held.free⟩

variable {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The real square is read, for each bound of the orders, in one neighbourhood for every order up to the bound; the
bounds and the far thresholds depend on the order. Source: `04-calculus.tex:34–77,197–241,540–605,675–687`. -/
def CoreSquare.OneRoomReads (S : CoreSquare P) : Prop :=
  ∀ top : ℕ, ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧ ∀ d ≤ top, ∃ M : ℝ, 0 < M ∧
    ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v)

/-- One neighbourhood up to each order is in particular a neighbourhood for each order. -/
theorem CoreSquare.OneRoomReads.regionReads {S : CoreSquare P} (h : S.OneRoomReads) : S.RegionReads := by
  intro d
  obtain ⟨N, opened, inside, every⟩ := h d
  obtain ⟨M, positive, reads⟩ := every d le_rfl
  exact ⟨N, M, opened, inside, positive, reads⟩

/-- The scalars of a square read, for each bound of the orders, in one neighbourhood up to the bound give the estimates
of the real square in one neighbourhood up to each order. Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem CoreSquare.oneRoomReads (S : CoreSquare P) {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ S.context.freeDomain)
    (reads : ∀ c, AtlasFarReadsFrom S.context (S.core c).toPacketAtlas
      (squareRealJetDemand (squareBase m n q k (Fin.append b u)) 0)) : S.OneRoomReads := by
  classical
  intro top
  let orders := (squareRealJetDemand (squareBase m n q k (Fin.append b u)) top).orderBound
  choose N opened inside every using fun c => reads c orders
  refine ⟨S.context.ordinaryDomain ∩ ⋂ c, (N c ∩ (S.core c).ordinaryDomain),
    S.context.ordinaryDomain_open.inter (isOpen_iInter_of_finite fun c => (opened c).inter (S.core c).ordinaryDomain_open),
    ⟨S.context.ordinary_contains, mem_iInter.mpr fun c => ⟨inside c, (S.core c).ordinary_contains⟩⟩, fun d le => ?_⟩
  choose M positive small using fun c => every c _ (squareRealJetDemand_keeps _ (Nat.zero_le d))
    ((squareRealJetDemand_keeps _ le).ordersBelow (squareRealJetDemand _ top).ordersBelow_orderBound)
    (squareBase_germ m n q k _ d)
  exact regionRead_at S nonneg wide d N M positive small

#print axioms AngularRoomLaw.farReadsFrom
#print axioms CoreSquare.OneRoomReads.regionReads
#print axioms CoreSquare.oneRoomReads

end Hilbert16.CleanRoom
