import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Transport of a Taylor coefficient on the current room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {sign : Bool} {j : Fin m}
  {x : ComplexSpace (n + k)} {a c : T}

/-- A Taylor term uses the actual background germs, the scale
values and the finite list of factors. Scale equality suffices
even if the logarithm branches differ.
Source: `04-calculus.tex:95–109,315–354`. -/
theorem Transfers.taylor (terms : List (TaylorTerm m j.val))
    (current : ∀ R : CurrentRoom C sign j, x ∈ R.domain → R.lift = a →
      ∃ S : CurrentRoom C sign j, x ∈ S.domain ∧ S.lift = c ∧
        ∀ᶠ y in 𝓝 x, (∀ i, R.scaleValue i y = S.scaleValue i y) ∧
          ∀ i, (C.background sign j i).value (R.background i) y =
            (C.background sign j i).value (S.background i) y)
    (factors : ∀ f : termFactors terms,
      Transfers ((C.backgroundAtlas f.1.1).raw sign ⟨j.castSucc,f.1.2⟩) x a c) :
    Transfers (taylorLifted C sign j terms) x a c := by
  rintro ⟨R,inside,mark⟩
  change TaylorRoom C sign j terms at R
  have room := (R.mem_domain x).mp inside
  obtain ⟨S,hs,tag,same⟩ := current R.room room.1 mark
  have moved (f) := factors f ⟨R.factor f,room.2 f,(R.factor_lift f).trans mark⟩
  let V : TaylorRoom C sign j terms :=
    ⟨S,fun f => (moved f).choose.representative,
      fun f => (moved f).choose.same_lift.trans tag.symm⟩
  refine ⟨⟨V,(V.mem_domain x).mpr ⟨hs,fun f => (moved f).choose.contains⟩,tag⟩,?_⟩
  have list : ∀ᶠ y in 𝓝 x, ∀ f, R.factorValue y f = V.factorValue y f :=
    Filter.eventually_all.mpr fun f => (moved f).choose_spec
  filter_upwards [same,list] with y hy hfac
  have hscale : ∀ i, R.room.scaleValue i y = V.room.scaleValue i y := hy.1
  have hbg : ∀ i, (C.background sign j i).value (R.room.background i) y =
      (C.background sign j i).value (V.room.background i) y := hy.2
  unfold CurrentRoom.scaleValue at hscale
  change R.value y = V.value y
  simp only [TaylorRoom.value,TaylorRoom.termValue,hfac,hbg,hscale]

namespace Calculation

theorem BandAgreement.background_germs (h : BandAgreement C sign j.castSucc x a c)
    (R : CurrentRoom C sign j) (inside : x ∈ R.domain) (mark : R.lift = a)
    (S : CurrentRoom C sign j) (hs : x ∈ S.domain) (tag : S.lift = c) :
    ∀ᶠ y in 𝓝 x, ∀ i, (C.background sign j i).value (R.background i) y =
      (C.background sign j i).value (S.background i) y := by
  apply Filter.eventually_all.mpr
  intro i
  obtain ⟨s,eq⟩ := (h j rfl i).1 ⟨R.background i,((R.mem_domain x).mp inside).2 i,
    (R.background_lift i).trans mark⟩
  let g := C.background sign j i
  filter_upwards [eq,(g.domain_open s.representative).mem_nhds s.contains,
    S.domain_open.mem_nhds hs] with y hy hu hv
  exact hy.trans (g.overlap s.representative (S.background i)
    (s.same_lift.trans (tag.symm.trans (S.background_lift i).symm))
    ⟨hu,((S.mem_domain y).mp hv).2 i⟩)

theorem HasTerms.taylor (C : PacketCore T F n b) (sign : Bool) (j : Fin m)
    (terms : List (TaylorTerm m j.val)) :
    HasTerms C sign j.castSucc (taylorLifted C sign j terms) := by
  refine ⟨(termFactors terms).toList.map (fun q => (some q.1,q.2)),fun x a c h paid => ?_⟩
  apply Transfers.taylor
  · intro R inside mark
    obtain ⟨S,hs,tag,scales⟩ := h.room R inside mark
    exact ⟨S,hs,tag,scales.and (h.background_germs R inside mark S hs tag)⟩
  · intro f
    exact paid (some f.1.1,f.1.2) (List.mem_map.mpr ⟨f.1,Finset.mem_toList.mpr f.2,rfl⟩)

#print axioms HasTerms.taylor

end Calculation
end Hilbert16.CleanRoom
