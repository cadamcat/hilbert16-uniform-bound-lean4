import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # A regular width on a selected product room

Selection and restriction leave the actual old scalar readings
unchanged on the retained product. The entire admitted width formula,
including derivatives and nested analytic arguments, therefore has the
same values and a regular unit on the smaller chart.
Source: `04-calculus.tex:197–209,223–241,561–615`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace PacketFormula

variable {d n m k : ℕ}

theorem map_identity (f : PacketFormula d n m k) : f.map id id id id = f := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => rfl
  | add f g hf hg | mul f g hf hg => simp [map,hf,hg]
  | deriv i f hf | freeDeriv i f hf => simp [map,hf]
  | analytic s G S fs ih =>
    simp only [map]
    congr 1
    exact funext ih

end PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected product admits the same formula and reads its
actual values on the entire smaller domain. -/
theorem Endpoint.formula_selected_cut {s : ℕ → ℕ} (hs : StrictMono s)
    {O : Set (Space U.n)} {V : Set (Space U.k)} (cut : Stage.cuttable U.slots O V)
    (points : ∀ a, U.anchors.point (s a) ∈ productSet O V)
    (f : U.Expression) (adm : Stage.wellFormed U.slots U.anchors f) :
    let E := (U.selectedCut hs cut points).endpoint
    Stage.wellFormed E.slots E.anchors f ∧
      EqOn (E.history.value f) (U.history.value f) E.field.core.realDomain := by
  let E := (U.selectedCut hs cut points).endpoint
  have hbase (i : Fin (U.d+1)) : (E.slots i).value = (U.slots i).value := rfl
  have scale : EqOn E.field.scale U.field.scale E.field.core.realDomain := by
    intro x hx
    exact (recutField_restriction O V U.field (cut.choose 0) (cut.choose_spec.complex 0)).scale x hx
  have tail (a : ℕ) : E.anchors.point a = U.anchors.point (s a) := rfl
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp E.field.core.ordinaryDomain_open E.b E.field.core.ordinary_contains
  have room (a : ℕ) (t : Space U.n) (ht : t ∈ ball U.b r) :
      Fin.append t (fun j => E.anchors.point a (Fin.natAdd U.n j)) ∈ E.field.core.realDomain := by
    apply (E.field.core.real_domain_product _).mpr
    refine ⟨by simpa only [Fin.append_left] using sub ht,?_⟩
    change (fun j : Fin U.k => Fin.append t (fun j => E.anchors.point a (Fin.natAdd U.n j)) (Fin.natAdd U.n j)) ∈ E.field.core.freeDomain
    have free : (fun j : Fin U.k => E.anchors.point a (Fin.natAdd U.n j)) ∈ E.field.core.freeDomain :=
      ((E.field.core.real_domain_product _).mp (E.anchors.admissible a)).2
    simpa only [Fin.append_right] using free
  have exactRead := PacketFormula.eval_map_eqOn (id : Fin (U.d+1) → Fin (U.d+1))
    (base := fun i => (U.slots i).value) (base' := fun i => (E.slots i).value) E.field.core.realDomain_open hbase scale f
  rw [PacketFormula.map_identity] at exactRead
  have new := PacketFormula.Admissible.transfer (id : Fin (U.d+1) → Fin (U.d+1))
    (base := fun i => (U.slots i).value) (base' := fun i => (E.slots i).value) E.field.core.realDomain_open hbase scale
    s hs.tendsto_atTop tail E.anchors.admissible hr room f adm
  rw [PacketFormula.map_identity] at new
  exact ⟨new,exactRead⟩

set_option backward.isDefEq.respectTransparency false in
/-- The regular width itself passes through the product cut, with
its strict exponent, all its argument tests and its positive limit. -/
theorem Width.Regular.selected_cut {s : ℕ → ℕ} (hs : StrictMono s)
    {O : Set (Space U.n)} {V : Set (Space U.k)} (cut : Stage.cuttable U.slots O V)
    (points : ∀ a, U.anchors.point (s a) ∈ productSet O V)
    {w : StageWidth U} (reg : w.Regular U) :
    let E := (U.selectedCut hs cut points).endpoint
    w.Regular E ∧ EqOn (w.current E) (w.current U) E.field.core.realDomain := by
  let E := (U.selectedCut hs cut points).endpoint
  obtain ⟨adm,bounded,c,hc,lim⟩ := reg
  obtain ⟨new,read⟩ := U.formula_selected_cut hs cut points w.unit adm
  have formulaAdm : Stage.wellFormed U.slots U.anchors w.formula := ⟨adm,trivial⟩
  obtain ⟨_,width⟩ := U.formula_selected_cut hs cut points w.formula formulaAdm
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp E.field.core.ordinaryDomain_open E.b E.field.core.ordinary_contains
  have room (a : ℕ) (t : Space U.n) (ht : t ∈ ball U.b r) :
      Fin.append t (fun j => E.anchors.point a (Fin.natAdd U.n j)) ∈ E.field.core.realDomain := by
    apply (E.field.core.real_domain_product _).mpr
    refine ⟨by simpa only [Fin.append_left] using sub ht,?_⟩
    change (fun j : Fin U.k => Fin.append t (fun j => E.anchors.point a (Fin.natAdd U.n j)) (Fin.natAdd U.n j)) ∈ E.field.core.freeDomain
    have free : (fun j : Fin U.k => E.anchors.point a (Fin.natAdd U.n j)) ∈ E.field.core.freeDomain :=
      ((E.field.core.real_domain_product _).mp (E.anchors.admissible a)).2
    simpa only [Fin.append_right] using free
  have tail (a : ℕ) : E.anchors.point a = U.anchors.point (s a) := rfl
  have newBound := PacketFormula.BoundedNear.transfer s hs.tendsto_atTop tail hr
    (fun a t ht => read (room a t ht)) bounded
  have newLim : Tendsto (E.history.value w.unit ∘ E.anchors.point) atTop (𝓝 c) :=
    (lim.comp hs.tendsto_atTop).congr fun a => (read (E.anchors.admissible a)).symm
  exact ⟨⟨new,newBound,c,hc,newLim⟩,width⟩

#print axioms PacketFormula.map_identity
#print axioms Endpoint.formula_selected_cut
#print axioms Width.Regular.selected_cut

end Hilbert16.CleanRoom
