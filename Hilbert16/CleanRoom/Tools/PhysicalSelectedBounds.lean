import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Selected terminal bounds on identical actual chart maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

variable {X X' I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X' I' E'}
  {L : Layout B e r} {M : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
/-- The selected exact square, domain and record maps retain the
same bounds and inverse, with the old width read on that selection. -/
theorem bounds_on_selected_maps
    {s : ℕ → ℕ} (physical : X.SelectedFields X' s)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (anchor : HEq M.anchor (L.anchor ∘ t))
    (square : HEq M.square (L.square ∘ t))
    (domain : HEq M.domain (L.domain ∘ t))
    (output : HEq M.output (L.output ∘ t))
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) :
    M.Bounds (ρ ∘ t) order powers accuracy := by
  obtain ⟨_,H,rfl,_,_,_⟩ := physical
  have ha := congrFun (eq_of_heq anchor)
  have hs := congrFun (eq_of_heq square)
  have hd := congrFun (eq_of_heq domain)
  have ho := congrFun (eq_of_heq output)
  obtain ⟨c,a₀,a₁,K,hc,ha₀,ha₁,hK,near⟩ := bounds
  refine ⟨c,a₀,a₁,K,hc,ha₀,ha₁,hK,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually near] with a old
  dsimp only [Function.comp_apply] at *
  rw [ha a,hs a,hd a,ho a]
  obtain ⟨room,room',jets,inv,norm,B,records⟩ := old
  refine ⟨room,room',jets,inv,norm,B,?_⟩
  intro p hp y hy
  have recordMap : M.inverseRecords a B.inverse y = L.inverseRecords (t a) B.inverse y := by
    unfold Layout.inverseRecords
    rw [ho a]
  rw [recordMap]
  exact records p hp y hy

end Layout

namespace Endpoint

variable {U V : Endpoint source}

/-- The division by the first nonzero paired monomial is the same
literal formula on a selected copy, and its nonzero limit survives
on the selected clock. -/
theorem UnitAt.selected_fields {i : Fin (U.d+1)} (unit : U.UnitAt i)
    {t : ℕ → ℕ} (ht : StrictMono t) (sel : U.SelectedFields V t) :
    ∃ j : Fin (V.d+1), HEq j i ∧ V.UnitAt j := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  obtain ⟨nz,ok,positive,limit⟩ := unit
  let f := U.division i nz
  have ok' : (H.packet f).isSome := by
    change (f.interpret U.slots B).isSome
    rw [← PacketFormula.interpret_regime_irrel U.slots U.anchors B f]
    exact ok
  have fieldEq := Stage.interpreted_regime_irrel U.slots U.anchors B f ok ok'
  refine ⟨i,HEq.rfl,nz,ok',?_,?_⟩
  · change ((f.interpret U.slots B).get ok').Positive
    rw [← fieldEq]
    exact positive
  · intro sign
    change let c := Germ.value ((((f.interpret U.slots B).get ok').core.tree.array sign).coeff 0 : Germ (𝓝 U.b) ℂ)
      c ≠ 0 ∧ Tendsto (fun a => (((f.interpret U.slots B).get ok').value (B.point a) : ℂ)) atTop (𝓝 c)
    dsimp only
    rw [← fieldEq]
    obtain ⟨nonzero,conv⟩ := limit sign
    refine ⟨nonzero,?_⟩
    rw [points]
    exact conv.comp ht.tendsto_atTop

end Endpoint

#print axioms Layout.bounds_on_selected_maps
#print axioms Endpoint.UnitAt.selected_fields

end Hilbert16.CleanRoom
