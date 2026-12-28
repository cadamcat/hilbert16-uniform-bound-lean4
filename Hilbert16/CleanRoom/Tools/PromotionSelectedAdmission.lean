import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The quantitative admission tests on selected literal fields

A selected copy of the actual fields preserves ordinary unit
regularity, correction positivity, and logarithmic sensitivity.
These tests can be read on the replay of the measured center.
Source: `05-elimination.tex:51–66,100–135,295–314,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Endpoint source} {t : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Each regular unit has the same selected ordinary limit and
the same admissible formula on the literal selected fields. -/
theorem Width.regular_on_selected_fields {w : StageWidth U} (reg : w.Regular U)
    (sel : U.SelectedFields V t) (ht : StrictMono t) :
    ∃ v : StageWidth V, HEq v w ∧ v.Regular V := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  obtain ⟨adm,bound,c,hc,lim⟩ := reg
  refine ⟨w,HEq.rfl,?_,?_,c,hc,?_⟩
  · change Stage.wellFormed U.slots B w.unit
    unfold Stage.wellFormed at adm ⊢
    rw [points]
    exact PacketFormula.Admissible.comp ht.tendsto_atTop w.unit adm
  · change PacketFormula.BoundedNear B.point U.b (U.history.value w.unit)
    rw [points]
    exact bound.comp ht.tendsto_atTop
  · change Tendsto (U.history.value w.unit ∘ B.point) atTop (𝓝 c)
    rw [points]
    exact lim.comp ht.tendsto_atTop

set_option backward.isDefEq.respectTransparency false in
/-- A relative correction has the same positive calculated field
and terminal constant on the literal selected fields. -/
theorem Correction.on_selected_fields {d n m k : ℕ} {v : Option (PacketFormula d n m k)}
    (corr : Correction U v) (sel : U.SelectedFields V t) (ht : StrictMono t) :
    Correction V v := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  cases v with
  | none => trivial
  | some f =>
    obtain ⟨g,eq,adm,ok,pos,coeff⟩ := corr
    have adm' : Stage.wellFormed U.slots B g := by
      unfold Stage.wellFormed at adm ⊢
      rw [points]
      exact PacketFormula.Admissible.comp ht.tendsto_atTop g adm
    have ok' : (H.packet g).isSome := by
      change (g.interpret U.slots B).isSome
      rw [← PacketFormula.interpret_regime_irrel U.slots U.anchors B g]
      exact ok
    refine ⟨g,eq,adm',ok',?_,?_⟩
    · change ((g.interpret U.slots B).get ok').Positive
      rw [← Stage.interpreted_regime_irrel U.slots U.anchors B g ok ok']
      exact pos
    · intro sign
      change ((((g.interpret U.slots B).get ok').core.tree.array sign).coeff 0) = 1
      rw [← Stage.interpreted_regime_irrel U.slots U.anchors B g ok ok']
      exact coeff sign

set_option backward.isDefEq.respectTransparency false in
/-- The selected width and the selected input axes retain the
same direct and feedback derivative estimates. -/
theorem LogSensitivity.on_selected_fields {w : StageWidth U} {v : StageWidth V}
    {ξ z : Fin (U.n+U.k)} {ξ' z' : Fin (V.n+V.k)} {margin : ℝ}
    (h : LogSensitivity U w ξ z margin)
    (sel : U.SelectedFields V t) (ht : StrictMono t)
    (width : HEq v w) (direct : HEq ξ' ξ) (feedback : HEq z' z) :
    LogSensitivity V v ξ' z' margin := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  have ew : v = w := eq_of_heq width
  have ex : ξ' = ξ := eq_of_heq direct
  have ez : z' = z := eq_of_heq feedback
  subst v
  subst ξ'
  subst z'
  obtain ⟨lim,K,hK,N,bound⟩ := h
  refine ⟨?_,K,hK,N,?_⟩
  · change Tendsto (fun a => w.current U (B.point a) *
      fderiv ℝ (Real.log ∘ w.current U) (B.point a) (Pi.single z 1)) atTop (𝓝 0)
    rw [points]
    exact lim.comp ht.tendsto_atTop
  · filter_upwards [ht.tendsto_atTop.eventually bound] with a ha
    change margin ≤ |fderiv ℝ (Real.log ∘ w.current U) (B.point a) (Pi.single ξ 1)| ∧
      |fderiv ℝ (Real.log ∘ w.current U) (B.point a) (Pi.single ξ 1)| ≤
        K * (1 + |Real.log (w.current U (B.point a))|)^N
    rw [points]
    exact ha

/-- A background with zero partial on the whole earlier common
room keeps that property on the selected room. -/
theorem noBackgroundEdge.selected {N : ℕ} {a : ℕ → Space N} {room : Set (Space N)}
    {ξ : Fin N} {g : Space N → ℝ} (h : noBackgroundEdge a room ξ g)
    (ht : StrictMono t) : noBackgroundEdge (a ∘ t) room ξ g := by
  obtain ⟨r,hr,ev⟩ := h
  exact ⟨r,hr,ht.tendsto_atTop.eventually ev⟩

#print axioms Width.regular_on_selected_fields
#print axioms Correction.on_selected_fields
#print axioms LogSensitivity.on_selected_fields
#print axioms noBackgroundEdge.selected

end Hilbert16.CleanRoom
