import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
import Hilbert16.FlagSequences.ExponentTransport
/-! # The width exponent at the actual paired first store

The correction changes the unit, and the passive retest extends the
old width exponent along the retained node embedding.
Source: `05-elimination.tex:103–135,295–317,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source}

private theorem corrected_width_exponent {D N M K D' N' M' K' : ℕ}
    (w : Width D N M K) (v : Width D' N' M' K') (c : Option (PacketFormula D' N' M' K'))
    (d : D' = D) (n : N' = N) (m : M' = M) (k : K' = K)
    (same : HEq w (v.corrected c)) : HEq w.exponent v.exponent := by
  subst D' N' M' K'
  rw [eq_of_heq same]
  cases c <;> rfl

private theorem extended_exponent_heq {M L M' L' : ℕ} {f : Fin M ↪o Fin L}
    {f' : Fin M' ↪o Fin L'} {u : Space M} {u' : Space M'}
    (m : M = M') (l : L = L') (node : HEq f f') (exponent : HEq u u') :
    HEq (extendScaleCoefficient f u) (extendScaleCoefficient f' u') := by
  subst M' L'
  rw [eq_of_heq node, eq_of_heq exponent]

set_option backward.isDefEq.respectTransparency false in
/-- The matched promotion width determines its exponent even when
earlier neutral steps have written ordinary slots. -/
theorem matched_promotion_exponent
    (B : Segment X I E) (C : Segment X J K) (i : ℕ)
    (q : Retention I J) (g : Retention (B.stage i) (C.stage i))
    (node : HEq g.node q.node)
    {d d' l l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i))
    (width : HEq w (v.width.corrected c)) (raised : HEq (g.raiseWidth w) (v'.width.corrected c')) :
    v'.exponent = extendScaleCoefficient q.node v.exponent := by
  obtain ⟨dU,nU,mU,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨dV,nV,mV,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have exponent := corrected_width_exponent w v.width c dU nU mU kU width
  have exponent' := corrected_width_exponent (g.raiseWidth w) v'.width c' dV nV mV kV raised
  have raisedExponent : HEq (extendScaleCoefficient g.node w.exponent) v'.exponent := exponent'
  exact eq_of_heq (raisedExponent.symm.trans (extended_exponent_heq mU.symm mV.symm node exponent))

set_option backward.isDefEq.respectTransparency false in
/-- The same, for a promotion replayed at another index of the new list. -/
theorem matched_promotion_exponent_at
    (B : Segment X I E) (C : Segment X J K) (i j : ℕ)
    (q : Retention I J) (g : Retention (B.stage i) (C.stage j))
    (node : HEq g.node q.node)
    {d d' l l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[j]? = some (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i))
    (width : HEq w (v.width.corrected c)) (raised : HEq (g.raiseWidth w) (v'.width.corrected c')) :
    v'.exponent = extendScaleCoefficient q.node v.exponent := by
  obtain ⟨dU,nU,mU,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨dV,nV,mV,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have exponent := corrected_width_exponent w v.width c dU nU mU kU width
  have exponent' := corrected_width_exponent (g.raiseWidth w) v'.width c' dV nV mV kV raised
  have raisedExponent : HEq (extendScaleCoefficient g.node w.exponent) v'.exponent := exponent'
  exact eq_of_heq (raisedExponent.symm.trans (extended_exponent_heq mU.symm mV.symm node exponent))

#print axioms matched_promotion_exponent
#print axioms matched_promotion_exponent_at

end Hilbert16.CleanRoom.Retention
