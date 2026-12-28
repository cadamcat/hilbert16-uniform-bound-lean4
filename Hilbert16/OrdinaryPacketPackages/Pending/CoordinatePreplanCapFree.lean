import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-! # Cap-free demand of the fitted coordinate source plan -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/- Two ordinary rooms with the same boxes and the same slack are equal:
the remaining fields are proofs. -/
private theorem ordinaryRoom_eq_of_boxes {n : ℕ} {b : Space n}
    {O O' : OrdinaryRoom n b}
    (hs : O.smaller = O'.smaller) (hl : O.larger = O'.larger) (hsl : O.slack = O'.slack) :
    O = O' := by
  cases hO : O with
  | mk s l so lo sc lc cg cc lcc ci sl sp sb =>
    cases hO' : O' with
    | mk s' l' so' lo' sc' lc' cg' cc' lcc' ci' sl' sp' sb' =>
      have hs' : s = s' :=
        ((congr_arg OrdinaryRoom.smaller hO).symm.trans hs).trans
          (congr_arg OrdinaryRoom.smaller hO')
      have hl' : l = l' :=
        ((congr_arg OrdinaryRoom.larger hO).symm.trans hl).trans
          (congr_arg OrdinaryRoom.larger hO')
      have hsl' : sl = sl' :=
        ((congr_arg OrdinaryRoom.slack hO).symm.trans hsl).trans
          (congr_arg OrdinaryRoom.slack hO')
      cases hs'
      cases hl'
      cases hsl'
      have hso : so = so' := proof_irrel so so'
      subst hso
      have hlo : lo = lo' := proof_irrel lo lo'
      subst hlo
      have hsc : sc = sc' := proof_irrel sc sc'
      subst hsc
      have hlc : lc = lc' := proof_irrel lc lc'
      subst hlc
      have hcg : cg = cg' := proof_irrel cg cg'
      subst hcg
      have hcc : cc = cc' := proof_irrel cc cc'
      subst hcc
      have hlcc : lcc = lcc' := proof_irrel lcc lcc'
      subst hlcc
      have hci : ci = ci' := proof_irrel ci ci'
      subst hci
      have hsp : sp = sp' := proof_irrel sp sp'
      subst hsp
      have hsb : sb = sb' := proof_irrel sb sb'
      subst hsb
      rfl

/- The ball cut of a room depends on the radius proof only through proof irrelevance. -/
private theorem ballRoom_proof_irrel {n : ℕ} {b : Space n}
    {O : OrdinaryRoom n b} {ρ : ℝ} (hρ hρ' : 0 < ρ) :
    ballRoom O ρ hρ = ballRoom O ρ hρ' :=
  ordinaryRoom_eq_of_boxes rfl rfl rfl

private theorem ballRoom_irrel {n : ℕ} {b : Space n}
    {O O' : OrdinaryRoom n b} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hO : O = O') (hρeq : ρ = ρ') :
    ballRoom O ρ hρ = ballRoom O' ρ' hρ' := by
  cases hO
  cases hρeq
  exact ballRoom_proof_irrel hρ hρ'

/- Cap-free demands that agree on every stored item agree as demands.
The proof fields are proofs of the same facts once the items agree. -/
private theorem capFree_of_data {m n k : ℕ} {b : Space n}
    {R S : PacketRequest m n k b}
    (hl : R.labels = S.labels)
    (hj : R.retainedJoins = S.retainedJoins)
    (hu : R.domainUses = S.domainUses)
    (hw : R.minimumSideWeight = S.minimumSideWeight)
    (hd : R.derivatives = S.derivatives)
    (ht : R.transitions = S.transitions)
    (hn : R.normalizations = S.normalizations)
    (hjet : R.jetOrder = S.jetOrder)
    (htay : R.taylorOrder = S.taylorOrder)
    (hb : R.backstep = S.backstep)
    (hbuf : R.angularBufferPowers = S.angularBufferPowers)
    (hs : R.safeIntervalLength = S.safeIntervalLength)
    (hc : R.collarWindowConstant = S.collarWindowConstant)
    (ho : R.ordinary = S.ordinary)
    (hr : R.ordinaryDomainRequirements = S.ordinaryDomainRequirements) :
    R.capFree = S.capFree := by
  cases hR : R.capFree with
  | mk lab joi use wgt wpos der dsub trn nrm jet tay bak bnn buf saf spos col cpos ord req =>
    cases hS : S.capFree with
    | mk lab' joi' use' wgt' wpos' der' dsub' trn' nrm' jet' tay' bak' bnn' buf' saf' spos'
        col' cpos' ord' req' =>
      have hlab : lab = lab' :=
        ((congr_arg CapFreeDemand.labels hR).symm.trans hl).trans
          (congr_arg CapFreeDemand.labels hS)
      have hjoi : joi = joi' :=
        ((congr_arg CapFreeDemand.retainedJoins hR).symm.trans hj).trans
          (congr_arg CapFreeDemand.retainedJoins hS)
      have huse : use = use' :=
        ((congr_arg CapFreeDemand.domainUses hR).symm.trans hu).trans
          (congr_arg CapFreeDemand.domainUses hS)
      have hwgt : wgt = wgt' :=
        ((congr_arg CapFreeDemand.minimumSideWeight hR).symm.trans hw).trans
          (congr_arg CapFreeDemand.minimumSideWeight hS)
      have hder : der = der' :=
        ((congr_arg CapFreeDemand.derivatives hR).symm.trans hd).trans
          (congr_arg CapFreeDemand.derivatives hS)
      have htrn : trn = trn' :=
        ((congr_arg CapFreeDemand.transitions hR).symm.trans ht).trans
          (congr_arg CapFreeDemand.transitions hS)
      have hnrm : nrm = nrm' :=
        ((congr_arg CapFreeDemand.normalizations hR).symm.trans hn).trans
          (congr_arg CapFreeDemand.normalizations hS)
      have hjet' : jet = jet' :=
        ((congr_arg CapFreeDemand.jetOrder hR).symm.trans hjet).trans
          (congr_arg CapFreeDemand.jetOrder hS)
      have htay' : tay = tay' :=
        ((congr_arg CapFreeDemand.taylorOrder hR).symm.trans htay).trans
          (congr_arg CapFreeDemand.taylorOrder hS)
      have hbak : bak = bak' :=
        ((congr_arg CapFreeDemand.backstep hR).symm.trans hb).trans
          (congr_arg CapFreeDemand.backstep hS)
      have hbuf' : buf = buf' :=
        ((congr_arg CapFreeDemand.angularBufferPowers hR).symm.trans hbuf).trans
          (congr_arg CapFreeDemand.angularBufferPowers hS)
      have hsaf : saf = saf' :=
        ((congr_arg CapFreeDemand.safeIntervalLength hR).symm.trans hs).trans
          (congr_arg CapFreeDemand.safeIntervalLength hS)
      have hcol : col = col' :=
        ((congr_arg CapFreeDemand.collarWindowConstant hR).symm.trans hc).trans
          (congr_arg CapFreeDemand.collarWindowConstant hS)
      have hord : ord = ord' :=
        ((congr_arg CapFreeDemand.ordinary hR).symm.trans ho).trans
          (congr_arg CapFreeDemand.ordinary hS)
      have hreq : req = req' :=
        ((congr_arg CapFreeDemand.ordinaryDomainRequirements hR).symm.trans hr).trans
          (congr_arg CapFreeDemand.ordinaryDomainRequirements hS)
      cases hlab
      cases hjoi
      cases huse
      cases hwgt
      cases hder
      cases htrn
      cases hnrm
      cases hjet'
      cases htay'
      cases hbak
      cases hbuf'
      cases hsaf
      cases hcol
      cases hord
      cases hreq
      have hwpos : wpos = wpos' := proof_irrel wpos wpos'
      subst hwpos
      have hdsub : dsub = dsub' := proof_irrel dsub dsub'
      subst hdsub
      have hbnn : bnn = bnn' := proof_irrel bnn bnn'
      subst hbnn
      have hspos : spos = spos' := proof_irrel spos spos'
      subst hspos
      have hcpos : cpos = cpos' := proof_irrel cpos cpos'
      subst hcpos
      rfl

/- The source plan keeps its uses when the inputs agree on uses, labels and transitions. -/
private theorem sourcePlan_domainUses_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (huses : R.domainUses = R'.domainUses) (hlabels : R.labels = R'.labels)
    (htrans : R.transitions = R'.transitions) :
    (buildInitialSourcePlan C R).working.domainUses =
      (buildInitialSourcePlan C R').working.domainUses := by
  have hband : R.mainBandUses = R'.mainBandUses := by
    unfold PacketRequest.mainBandUses
    rw [hlabels]
  rw [buildInitialSourcePlan_domainUses, buildInitialSourcePlan_domainUses, huses, htrans, hband]

/- The source plan's labels come from the request, zero prefixes and transition parents. -/
private theorem sourcePlan_labels_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (hlabels : R.labels = R'.labels) (htrans : R.transitions = R'.transitions) :
    (buildInitialSourcePlan C R).working.labels =
      (buildInitialSourcePlan C R').working.labels := by
  ext x
  rw [mem_buildInitialSourcePlan_labels C R x, mem_buildInitialSourcePlan_labels C R' x,
    hlabels, htrans]

/- The fitted working request keeps every item of the initial source plan except the room,
which is the ball cut of the source floor. -/
private theorem coordinatePreplan_labels
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.labels =
      (buildInitialSourcePlan (coordinateCore P j) R).working.labels := rfl

private theorem coordinatePreplan_domainUses
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.domainUses =
      (buildInitialSourcePlan (coordinateCore P j) R).working.domainUses := rfl

private theorem coordinatePreplan_retainedJoins
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.retainedJoins = R.retainedJoins := rfl

private theorem coordinatePreplan_minimumSideWeight
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.minimumSideWeight = R.minimumSideWeight := rfl

private theorem coordinatePreplan_derivatives
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.derivatives = R.derivatives := rfl

private theorem coordinatePreplan_transitions
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.transitions = R.transitions := rfl

private theorem coordinatePreplan_normalizations
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.normalizations = R.normalizations := rfl

private theorem coordinatePreplan_jetOrder
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.jetOrder = R.jetOrder := rfl

private theorem coordinatePreplan_taylorOrder
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.taylorOrder = R.taylorOrder := rfl

private theorem coordinatePreplan_backstep
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.backstep = R.backstep := rfl

private theorem coordinatePreplan_angularBufferPowers
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.angularBufferPowers = R.angularBufferPowers := rfl

private theorem coordinatePreplan_safeIntervalLength
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.safeIntervalLength = R.safeIntervalLength := rfl

private theorem coordinatePreplan_collarWindowConstant
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.collarWindowConstant = R.collarWindowConstant := rfl

private theorem coordinatePreplan_requirements
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.ordinaryDomainRequirements =
      R.ordinaryDomainRequirements := rfl

private theorem coordinatePreplan_ordinary
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.ordinary =
      ballRoom (sourceFloor (coordinateCore P j) R.ordinary)
        (coordinateSourceRadius P.core R) (coordinateSourceRadius_pos P.core R) := rfl

/- Proof sketch. coordinateSourceRadius reads only requested uses and
transitions, so full capFree equality makes its real radius equal.
fittedSourcePlan_working exposes buildInitialSourcePlan with its room
replaced by ballRoom (sourceFloor _ R.ordinary) at that radius. The source
plan's generated uses and labels depend only on the same finite items;
all other working fields are copied from R. Equal actual ordinary rooms
give identical sourceFloor arguments, so its existing chosen room is the
same. Substitute the retained fields, use proof irrelevance, and forget caps. -/
/-- The fitted coordinate source plan depends only on the full cap-free demand.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
theorem coordinatePreplan_capFree
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (j : Fin n)
    (R R' : PacketRequest m n k b) (hR : R.capFree = R'.capFree) :
    (coordinatePreplan P j R).working.capFree =
      (coordinatePreplan P j R').working.capFree := by
  have hlabels : R.labels = R'.labels :=
    congr_arg CapFreeDemand.labels hR
  have hjoins : R.retainedJoins = R'.retainedJoins :=
    congr_arg CapFreeDemand.retainedJoins hR
  have huses : R.domainUses = R'.domainUses :=
    congr_arg CapFreeDemand.domainUses hR
  have hweight : R.minimumSideWeight = R'.minimumSideWeight :=
    congr_arg CapFreeDemand.minimumSideWeight hR
  have hderiv : R.derivatives = R'.derivatives :=
    congr_arg CapFreeDemand.derivatives hR
  have htrans : R.transitions = R'.transitions :=
    congr_arg CapFreeDemand.transitions hR
  have hnorm : R.normalizations = R'.normalizations :=
    congr_arg CapFreeDemand.normalizations hR
  have hjet : R.jetOrder = R'.jetOrder :=
    congr_arg CapFreeDemand.jetOrder hR
  have htaylor : R.taylorOrder = R'.taylorOrder :=
    congr_arg CapFreeDemand.taylorOrder hR
  have hback : R.backstep = R'.backstep :=
    congr_arg CapFreeDemand.backstep hR
  have hbuf : R.angularBufferPowers = R'.angularBufferPowers :=
    congr_arg CapFreeDemand.angularBufferPowers hR
  have hsafe : R.safeIntervalLength = R'.safeIntervalLength :=
    congr_arg CapFreeDemand.safeIntervalLength hR
  have hcollar : R.collarWindowConstant = R'.collarWindowConstant :=
    congr_arg CapFreeDemand.collarWindowConstant hR
  have hord : R.ordinary = R'.ordinary :=
    congr_arg CapFreeDemand.ordinary hR
  have hreq : R.ordinaryDomainRequirements = R'.ordinaryDomainRequirements :=
    congr_arg CapFreeDemand.ordinaryDomainRequirements hR
  have hradius : coordinateSourceRadius P.core R = coordinateSourceRadius P.core R' := by
    unfold coordinateSourceRadius coordinateSourceRadii PacketRequest.mainBandUses
    rw [huses, htrans, hlabels]
  have hfloor : sourceFloor (coordinateCore P j) R.ordinary =
      sourceFloor (coordinateCore P j) R'.ordinary :=
    congr_arg (sourceFloor (coordinateCore P j)) hord
  have hball : ballRoom (sourceFloor (coordinateCore P j) R.ordinary)
        (coordinateSourceRadius P.core R) (coordinateSourceRadius_pos P.core R) =
      ballRoom (sourceFloor (coordinateCore P j) R'.ordinary)
        (coordinateSourceRadius P.core R') (coordinateSourceRadius_pos P.core R') :=
    ballRoom_irrel (coordinateSourceRadius_pos P.core R) (coordinateSourceRadius_pos P.core R')
      hfloor hradius
  have hdu : (buildInitialSourcePlan (coordinateCore P j) R).working.domainUses =
      (buildInitialSourcePlan (coordinateCore P j) R').working.domainUses :=
    sourcePlan_domainUses_eq (coordinateCore P j) huses hlabels htrans
  apply capFree_of_data
  · rw [coordinatePreplan_labels P j R, coordinatePreplan_labels P j R']
    exact sourcePlan_labels_eq (coordinateCore P j) hlabels htrans
  · rw [coordinatePreplan_retainedJoins P j R, coordinatePreplan_retainedJoins P j R']
    exact hjoins
  · rw [coordinatePreplan_domainUses P j R, coordinatePreplan_domainUses P j R']
    exact hdu
  · rw [coordinatePreplan_minimumSideWeight P j R, coordinatePreplan_minimumSideWeight P j R']
    exact hweight
  · rw [coordinatePreplan_derivatives P j R, coordinatePreplan_derivatives P j R']
    exact hderiv
  · rw [coordinatePreplan_transitions P j R, coordinatePreplan_transitions P j R']
    exact htrans
  · rw [coordinatePreplan_normalizations P j R, coordinatePreplan_normalizations P j R']
    exact hnorm
  · rw [coordinatePreplan_jetOrder P j R, coordinatePreplan_jetOrder P j R']
    exact hjet
  · rw [coordinatePreplan_taylorOrder P j R, coordinatePreplan_taylorOrder P j R']
    exact htaylor
  · rw [coordinatePreplan_backstep P j R, coordinatePreplan_backstep P j R']
    exact hback
  · rw [coordinatePreplan_angularBufferPowers P j R, coordinatePreplan_angularBufferPowers P j R']
    exact hbuf
  · rw [coordinatePreplan_safeIntervalLength P j R, coordinatePreplan_safeIntervalLength P j R']
    exact hsafe
  · rw [coordinatePreplan_collarWindowConstant P j R,
      coordinatePreplan_collarWindowConstant P j R']
    exact hcollar
  · rw [coordinatePreplan_ordinary P j R, coordinatePreplan_ordinary P j R']
    exact hball
  · rw [coordinatePreplan_requirements P j R, coordinatePreplan_requirements P j R']
    exact hreq

end Hilbert16.OrdinaryPacketPackages
