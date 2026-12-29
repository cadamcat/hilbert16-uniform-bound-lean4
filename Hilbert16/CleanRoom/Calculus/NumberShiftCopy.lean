import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.ZeroTargets.MovedChildWindow
/-! # The shifted copy of a coupled family with its constants displayed

The shifted copy of a coupled family with a quantitative control (as `exists_coupledShiftCopy`), with the source
precision of the copy's coupling, the angle bounds of its control and the comparison of its proxies equal to the
original's, and an upgrade back to the original of the same precision (`exists_coupledShiftCopy_explicit`).
Source: `03-separation.tex:106–112,1243–1256,1380–1392`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private lemma geometry_coupledDomain_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (q : Fin m) :
    coupledDomain G1 sign q = coupledDomain G2 sign q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_coupledInterior_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (j q : Fin m) :
    coupledInterior G1 sign j q = coupledInterior G2 sign j q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_coupledClosedInterior_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (j q : Fin m) :
    coupledClosedInterior G1 sign j q = coupledClosedInterior G2 sign j q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_sideWeight_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2) :
    G1.sideWeight = G2.sideWeight := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_field_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    {α : Sort _} (f : ∀ {P : FreePath F}, AngularGeometry P → α) :
    f G1 = f G2 := by
  subst hpath
  cases hgeometry
  rfl

/-- The copy's window lies in the original window: it starts later on the same path. -/
private lemma copy_inWindow {R : PacketRequest m n k b} {B : ℝ} {hle : R.backstep ≤ B}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep B hle)}
    (hpath : U.path = T.path) (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - B)
    {H : RateThreshold m} {u : ℝ} (h : U.InWindow H u) : T.InWindow H u :=
  ⟨hs.trans h.1, hpath ▸ h.2⟩

private noncomputable def copyCoupledPacket {R : PacketRequest m n k b}
    {B : ℝ} {hle : R.backstep ≤ B}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep B hle)}
    (hpath : U.path = T.path) (hordinary : U.ordinary = T.ordinary)
    (hgeometry : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - B)
    {E : PacketEvaluation C T} {sign : Bool} {q : Fin m} {ν : Space m}
    {H : RateThreshold m} (P : CoupledPacket E sign q ν H) :
    CoupledPacket (transportPacketEvaluation hpath hordinary hgeometry E) sign q ν H where
  normalization_dominance := by
    rw [geometry_sideWeight_eq hpath hgeometry]
    exact P.normalization_dominance
  piece := fun j hj => by
    have hroom := congrArg BandRoom.domain (geometry_room_eq hpath hgeometry sign j)
    exact transportFormulaEvaluation hpath hordinary hgeometry E
      (coupledFormula sign j q ν)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ν j⟩)
      ((U.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ν j⟩)
      (by rw [hroom]) (P.piece j hj)
  piece_domain := by
    intro j hj z hz htop
    have hroom := geometry_room_eq hpath hgeometry sign j
    refine P.piece_domain j hj z ⟨?_, copy_inWindow hpath hs hz.2⟩ ?_
    · have h := hz.1
      change z ∈ (U.geometry.room sign j).belowSide at h
      rw [hroom] at h
      exact h
    · intro hjq
      have h := htop hjq
      rw [hroom] at h
      exact h
  value := P.value
  smooth := by
    rw [geometry_coupledDomain_eq hpath hgeometry sign q]
    exact fun z hz hw => P.smooth z hz (copy_inWindow hpath hs hw)
  central_holomorphic := by
    rw [geometry_coupledInterior_eq hpath hgeometry sign C.firstBand q,
      geometry_coupledDomain_eq hpath hgeometry sign q]
    exact fun z hz hw => P.central_holomorphic z hz (copy_inWindow hpath hs hw)
  interior_identity := by
    intro j hj z hinside hdomain hw
    rw [geometry_coupledInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    exact P.interior_identity j hj z hinside hdomain (copy_inWindow hpath hs hw)
  closed_interior_local := by
    intro j hj z hinside hdomain hw
    rw [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    exact P.closed_interior_local j hj z hinside hdomain (copy_inWindow hpath hs hw)
  joinRule := fun j hj => by
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    exact {
      value := (P.joinRule j hj).value
      smooth := by
        simpa only [hcollar] using (P.joinRule j hj).smooth
      real_range := by
        intro z hz
        have hz' : z ∈ (T.geometry.room sign j).collar := by
          simpa only [hcollar] using hz
        exact (P.joinRule j hj).real_range z hz' }
  join_left := by
    intro j hj z hz hside
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hside' : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
        (T.geometry.room sign j).collarWidth z.re / 2 := by simpa only [hroom] using hside
    change (P.joinRule j hj).value z = 0
    exact P.join_left j hj z hz' hside'
  join_right := by
    intro j hj z hz hside
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hside' : (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z := by
      simpa only [hroom] using hside
    change (P.joinRule j hj).value z = 1
    exact P.join_right j hj z hz' hside'
  interpolation := by
    intro j hj z hz hdomain hw
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    change P.value z = (1 - (P.joinRule j hj).value z) *
      (P.piece j hj.le).jet [] z + (P.joinRule j hj).value z *
      (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩
        (by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj)).jet [] z
    exact P.interpolation j hj z hz' hdomain' (copy_inWindow hpath hs hw)
  rate := P.rate
  rate_smooth := by
    intro l hl
    rw [geometry_coupledDomain_eq hpath hgeometry sign q]
    exact P.rate_smooth l hl
  rate_piece := by
    intro j hj l z hl hinside hdomain
    rw [geometry_coupledInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l z] using
      P.rate_piece j hj l z hl hinside hdomain
  rate_interpolation := by
    intro j hj l z hl hz hdomain
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l z,
      geometry_determination_any_scale_eq hpath hgeometry sign ⟨j.val + 1, by omega⟩ l z] using
      P.rate_interpolation j hj l z hl hz' hdomain'
  closed_rate_local := by
    intro j hj l z hl hinside hdomain
    have hinside' : z ∈ coupledClosedInterior T.geometry sign j q := by
      simpa only [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] using hinside
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    filter_upwards [P.closed_rate_local j hj l z hl hinside' hdomain'] with w hw
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l w] using hw
  cover := by
    intro z hdomain
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    rcases P.cover z hdomain with hclosed | hjoin
    · rcases hclosed with ⟨j, hj, hz⟩
      have hz' : z ∈ coupledClosedInterior U.geometry sign j q := by
        simpa only [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] using hz
      exact Or.inl ⟨j, hj, hz'⟩
    · rcases hjoin with ⟨j, hj, hz⟩
      have hz' : z ∈ (U.geometry.room sign j).collar := by
        simpa only [congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)] using hz
      exact Or.inr ⟨j, hj, hz'⟩
  joinConstant := P.joinConstant
  joinConstant_positive := P.joinConstant_positive
  joinPrecision := P.joinPrecision
  joinPrecision_positive := P.joinPrecision_positive
  join_error := by
    intro j hj z hz hready
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hready' : T.InWindow H z.re := copy_inWindow hpath hs hready
    have hcost : U.path.joinCost j z.re = T.path.joinCost j z.re := by rw [hpath]
    change ‖(P.piece j hj.le).jet [] z -
        (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩
          (by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      P.joinConstant * Real.exp (-P.joinPrecision * U.path.joinCost j z.re)
    rw [hcost]
    exact P.join_error j hj z hz' hready'
  sourceCount := P.sourceCount
  sourceBand := P.sourceBand
  sourceBand_le := P.sourceBand_le
  source := fun r => transportPacketSource hpath hordinary hgeometry (P.source r)
  source_in_band := by
    intro r
    change Function.support (P.source r).value ⊆
      (U.geometry.room sign (P.sourceBand r)).domain
    simpa only [congrArg BandRoom.domain
      (geometry_room_eq hpath hgeometry sign (P.sourceBand r))] using P.source_in_band r
  source_stops_at_join := by
    intro r z hnz hj
    simpa only [geometry_room_eq hpath hgeometry sign (P.sourceBand r)] using
      P.source_stops_at_join r z hnz hj
  exact_defect := by
    intro z hz hready
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hz
    have hready' : T.InWindow H z.re := copy_inWindow hpath hs hready
    simpa only [hpath, transportPacketSource] using P.exact_defect z hz hready'

private noncomputable def copyCoupledFamily {R : PacketRequest m n k b}
    {B : ℝ} {hle : R.backstep ≤ B} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {q : Fin m} {ν : Space m}
    (G : CoupledFamily A E q ν)
    (tests : ι → PacketTest F n b (R.withBackstep B hle))
    (hpath : ∀ i, (tests i).path = (A.test i).path)
    (hordinary : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hgeometry : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - B) :
    CoupledFamily (transportControlledPacketTests A tests hpath hordinary hgeometry caps)
      (fun i => transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i) (E i)) q ν where
  bounds := transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds
  packet := by
    intro i sign
    have hthreshold :
        (transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds).threshold =
          G.bounds.threshold := rfl
    simpa only [transportControlledPacketTests, hthreshold] using
      copyCoupledPacket (hpath i) (hordinary i) (hgeometry i) (hs i) (G.packet i sign)
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := G.source_count
  source_precision := G.source_precision
  source_prefactor := G.source_prefactor
  source_cost := G.source_cost
  join_precision := G.join_precision
  join_constant := G.join_constant

end Hilbert16.CleanRoom
