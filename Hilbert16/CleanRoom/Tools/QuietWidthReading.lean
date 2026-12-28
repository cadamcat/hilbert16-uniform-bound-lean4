import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningWidthSites
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
/-! # Exact width readings at a preliminary storage boundary

The stores and selections before the first thickness only append
scalar slots. Their common input map is the identity. A formula
using the earlier scalar slots, including ordinary and free
derivatives, reads the very same value on the retained open room.
Source: `05-elimination.tex:233–245,254–281,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace PacketFormula

variable {count count' n m k : ℕ}

/-- The slot-wise agreement is needed only on the common open room,
including when a stored argument is differentiated. -/
theorem eval_map_eqOn_room (τ : Fin count → Fin count')
    {base : Fin count → Space (n+k) → ℝ} {base' : Fin count' → Space (n+k) → ℝ}
    {scale scale' : Space (n+k) → Space m} {S : Set (Space (n+k))} (hS : IsOpen S)
    (hbase : ∀ i, EqOn (base' (τ i)) (base i) S) (hscale : EqOn scale' scale S) :
    ∀ g : PacketFormula count n m k,
      EqOn (eval base' scale' (g.map τ id id id)) (eval base scale g) S
  | .base i => hbase i
  | .ordinary _ => fun _ _ => rfl
  | .const _ => fun _ _ => rfl
  | .monomial γ => fun x hx => by simp only [map,eval,id,hscale hx]
  | .add f g => fun x hx => by
      simp only [map,eval]
      rw [eval_map_eqOn_room τ hS hbase hscale f hx,eval_map_eqOn_room τ hS hbase hscale g hx]
  | .mul f g => fun x hx => by
      simp only [map,eval]
      rw [eval_map_eqOn_room τ hS hbase hscale f hx,eval_map_eqOn_room τ hS hbase hscale g hx]
  | .deriv j f => fun x hx => by
      simp only [map,eval,id]
      rw [((eval_map_eqOn_room τ hS hbase hscale f).eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
  | .freeDeriv j f => fun x hx => by
      simp only [map,eval,id]
      rw [((eval_map_eqOn_room τ hS hbase hscale f).eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
  | .analytic s G U args => fun x hx => by
      simp only [map,eval]
      congr 2
      funext i
      rw [eval_map_eqOn_room τ hS hbase hscale (args i) hx]

end PacketFormula

namespace Endpoint.Earlier

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I U : Endpoint source} {w : StageWidth I} {j : ℕ} {v : StageWidth U}

set_option backward.isDefEq.respectTransparency false in
/-- A shifted formula reads the exact initial width through the
identity input map of preliminary stores and selections. -/
theorem shifted_width_read (h : I.Earlier U) (same : I.SameInputs U)
    (count : U.d+1=I.d+1+j) (ordinary : U.n=I.n) (flag : U.m=I.m) (free : U.k=I.k)
    (shift : HEq v (w.shift j)) :
    EqOn (v.current U) (w.current I ∘ I.inputAt U h) U.field.core.realDomain := by
  rcases I with ⟨TagI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩
  rcases U with ⟨TagU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩
  change NU=NI at ordinary
  change MU=MI at flag
  change KU=KI at free
  subst NU MU KU
  let I := HI.endpoint
  let U := HU.endpoint
  change U.d+1=I.d+1+j at count
  let eq : dI+1+j=dU+1 := count.symm
  let τ : Fin (dI+1) → Fin (dU+1) := Fin.cast eq ∘ Fin.castAdd j
  have units : v.unit = w.unit.map τ id id id := by
    have H {d d' : ℕ} (a : Width d NI MI KI) (c : Width d' NI MI KI)
        (size : d+j=d') (same : HEq c (a.shift j)) :
        c.unit = a.unit.map (Fin.cast size ∘ Fin.castAdd j) id id id := by
      subst d'
      obtain rfl := eq_of_heq same
      rfl
    exact H w v eq shift
  have exp : v.exponent = w.exponent := by
    have H {d d' : ℕ} (a : Width d NI MI KI) (c : Width d' NI MI KI)
        (size : d+j=d') (same : HEq c (a.shift j)) : c.exponent=a.exponent := by
      subst d'
      obtain rfl := eq_of_heq same
      rfl
    exact H w v eq shift
  have map : I.inputAt U h = id := by
    obtain ⟨_,_,read⟩ := same
    funext x i
    exact read x i
  have slots : ∀ i, EqOn (fun x => (YU (τ i)).value x) (YI i).value U.field.core.realDomain := by
    intro i x hx
    have value := h.slot i (τ i) rfl x hx
    change (YU (τ i)).value x = (YI i).value (I.inputAt U h x) at value
    rw [map] at value
    exact value
  have scale : EqOn (YU 0).scale (YI 0).scale U.field.core.realDomain := by
    intro x hx
    obtain ⟨_,read⟩ := h.current
    funext i
    have value := read x hx i
    change (YI 0).scale (I.inputAt U h x) i = (YU 0).scale x i at value
    rw [map] at value
    exact value.symm
  intro x hx
  change v.current U x = w.current I (I.inputAt U h x)
  rw [map,id_eq,Width.current_product,Width.current_product,exp]
  have unit := PacketFormula.eval_map_eqOn_room τ
    (base := fun i => (YI i).value) (base' := fun i => (YU i).value)
    (scale := (YI 0).scale) (scale' := (YU 0).scale) U.field.core.realDomain_open slots scale w.unit hx
  change U.history.value (w.unit.map τ id id id) x = I.history.value w.unit x at unit
  rw [units,unit]
  change I.history.value w.unit x * (YU 0).monomial (exponentOfCoordinates MI w.exponent) x =
    I.history.value w.unit x * (YI 0).monomial (exponentOfCoordinates MI w.exponent) x
  rw [RealPacketField.monomial,RealPacketField.monomial,scale hx]

#print axioms shifted_width_read

end Endpoint.Earlier
end Hilbert16.CleanRoom
