import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.RegularInverseReadings
import Hilbert16.CleanRoom.Tools.RegularWidthCut
import Hilbert16.CleanRoom.Tools.RetestedOrdinaryFormulas
import Hilbert16.CleanRoom.Tools.TransportedWidthCharges
import Hilbert16.Retest.PrefixSupport
/-! # The width on the chosen regular retest

After the initial ordinary readings have been stored and the active
regular prefix completed, all slots, independent derivatives and
analytic operations of any prescribed regular multiplier can be
read in the actual final coordinates. Its selected power comparison
and divisor bounds agree with those of the initial chart.
Source: `05-elimination.tex:264–281,636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual regular prefix and its old coordinate readings
supply the arbitrary realized width, including its collected
moderate divisors. No restriction on the chosen analytic unit is added. -/
theorem transport_width_with_readings (Q : Segment X J U)
    (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (dim : J.n+J.k = U.n+U.k)
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    (kept : J.AnchorsKept U Q.earlier) (K : ℝ)
    (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧ ‖fderiv ℝ back (J.anchors.point a)‖ ≤ K) :
    ∃ v : StageWidth U, HEq v.exponent w.exponent ∧ v.Regular U ∧ v.moderateUnit U ∧
      ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
        v.current U (W.point a) = w.current J (Q.atStart (W.point a)) := by
  obtain ⟨base,baseForm,bases⟩ := Q.initial_slot_formulas
  obtain ⟨inv,invAdm,invPos,invRead⟩ := Q.regularInverseReadings calculus dim ord form read back inverse kept K bound
  have arity := Q.sameFlag
  rcases J with ⟨Tag,M,K₀,N,d,G,c,Y,B,H⟩
  rcases U with ⟨Tag',M',K',N',d',G',c',Z,B',H'⟩
  change M = M' at arity
  subst M'
  let J := H.endpoint
  let U := H'.endpoint
  change Segment X J U at Q
  change StageWidth J at w
  change (Fin (d+1) → PacketFormula (d'+1) N' M K') at base
  change (Fin N → PacketFormula (d'+1) N' M K') at ord
  change (Fin (N+K₀) → Fin (N'+K') → PacketFormula (d'+1) N' M K') at inv
  have baseAdm (i : Fin (d+1)) : Stage.wellFormed Z B' (base i) := by
    obtain ⟨j,_,eq⟩ := baseForm i
    rw [eq]
    trivial
  have ordAdm (i : Fin N) : Stage.wellFormed Z B' (ord i) := by
    rcases form i with ⟨j,eq⟩ | ⟨j,eq⟩ <;> rw [eq] <;> trivial
  let v : StageWidth U := ⟨w.exponent,w.strict,PacketFormula.through base ord inv w.unit⟩
  obtain ⟨regular,width⟩ := H.transport_regular_width H' Q.earlier calculus base ord inv baseAdm ordAdm invAdm
    bases read invRead w reg
  have moderate : v.moderateUnit U :=
    H.transported_width_moderate H' Q.earlier base ord inv baseForm form invPos w paid kept v regular rfl (width B')
  exact ⟨v,HEq.rfl,regular,moderate,width⟩

#print axioms transport_width_with_readings

end Hilbert16.CleanRoom.Segment
