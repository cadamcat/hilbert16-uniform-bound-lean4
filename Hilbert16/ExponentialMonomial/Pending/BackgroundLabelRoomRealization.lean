import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundLabelRoomJet
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual background transitions realized in adjacent ambient rooms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

private theorem eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

private theorem atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms,
      List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private theorem backgroundLabelTransition_eval {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (l : Fin m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundLabelTransition l sign j α terms).eval v x =
      v (.backgroundRaw l sign ⟨j.castSucc, α⟩) x -
        (terms.map fun (a : ℝ) =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (.logarithm sign j j) x)) *
            v (.backgroundRaw l sign (PacketLabel.child j α a)) x).sum := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, eval_sum, List.map_map, Function.comp_def]
  ring

private theorem mem_atoms_parent {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    (PacketAtom.backgroundRaw (C := C) l sign ⟨j.castSucc, α⟩) ∈
      (PacketFormula.backgroundLabelTransition l sign j α terms).atoms := by
  simp [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms]

private def childTerm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketFormula C :=
  PacketFormula.mul
    (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(t : ℂ)))
      (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
    (PacketFormula.atom (PacketAtom.backgroundRaw l sign (PacketLabel.child j α t)))

private theorem bgLabelTransition_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    PacketFormula.backgroundLabelTransition l sign j α terms =
      PacketFormula.sub
        (PacketFormula.atom (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (childTerm (C := C) l sign j α))) := rfl

private theorem mem_atoms_child {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    {a : ℝ} (ha : a ∈ terms) :
    (PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a)) ∈
      (PacketFormula.backgroundLabelTransition l sign j α terms).atoms := by
  rw [bgLabelTransition_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [childTerm, PacketFormula.atoms]

private theorem mem_atoms_log {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    {a : ℝ} (ha : a ∈ terms) :
    (PacketAtom.logarithm (C := C) sign j j) ∈
      (PacketFormula.backgroundLabelTransition l sign j α terms).atoms := by
  rw [bgLabelTransition_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [childTerm, PacketFormula.atoms]

private theorem atlasChildTerms_eq_map {m d : ℕ} (l : Fin m) (α : Space d)
    (children : Finset ℝ) :
    atlasChildTerms l α children =
      children.toList.map (fun a => TaylorTerm.factor l (Fin.snoc α a)) := by
  simp [atlasChildTerms, atlasChildSeries, List.map_map]

private theorem mem_termFactors_atlasChildTerms {m d : ℕ} {l : Fin m} {α : Space d}
    {children : Finset ℝ} {f : Fin m × Space (d + 1)}
    (hf : f ∈ termFactors (atlasChildTerms l α children)) :
    f.1 = l ∧ ∃ a ∈ children, f.2 = Fin.snoc α a := by
  rw [atlasChildTerms_eq_map, termFactors, List.mem_toFinset, List.mem_flatMap] at hf
  obtain ⟨τ, hτ, hfτ⟩ := hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ
  rw [TaylorTerm.factor, List.mem_singleton] at hfτ
  exact ⟨by rw [hfτ], a, by simpa using ha, by rw [hfτ]⟩

private theorem series_value_atlasChildSeries {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {j : Fin m} {hn : j.val + 1 < m} (l : Fin m) {α : Space j.val}
    {children : Finset ℝ}
    (S : TaylorRoom C sign ⟨j.val + 1, hn⟩ (atlasChildTerms l α children))
    (s : CurrentRoom C sign j) (x : ComplexSpace (n + k)) :
    TaylorSeries.value (S.valuation x) (s.scaleValue j x) (atlasChildSeries l α children) =
      (children.toList.map fun (a : ℝ) =>
        Complex.exp (-(a : ℂ) * s.scaleValue j x) *
          (S.valuation x).factor (l, Fin.snoc α a)).sum := by
  unfold TaylorSeries.value atlasChildSeries TaylorSeries.weight
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  simp only [Function.comp_apply]
  congr 1
  simp [TaylorTerm.factor, TaylorTerm.value]

private theorem pointTaylorRoom {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain)
    (hfac : ∀ f ∈ termFactors terms,
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩) :
    ∃ S : TaylorRoom C sign band terms,
      T.input z ∈ S.domain ∧ S.room.lift = E.lift sign band := by
  classical
  obtain ⟨room, hx, hroom_lift, -, -⟩ := exists_band_room E sign band hz
  have hfacRep : ∀ f : termFactors terms,
      ∃ s : ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).Representative,
        ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).tag s =
            E.lift sign band ∧
          T.input z ∈
            ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain s := by
    intro f
    have hzD := hfac f.1 f.2
    obtain ⟨W', s, _, hzW', hstag, hsloc⟩ :=
      (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).locally_represented z hzD
    exact ⟨s, hstag.trans (E.backgroundRaw_lift f.1.1 sign band f.1.2),
      (hsloc z ⟨hzW', hzD⟩).1⟩
  choose s hs_tag hs_mem using hfacRep
  let Rt : TaylorRoom C sign band terms :=
    { room := room
      factor := s
      factor_lift := fun f => (hs_tag f).trans hroom_lift.symm }
  exact ⟨Rt, (Rt.mem_domain _).mpr ⟨hx, hs_mem⟩, hroom_lift⟩

/-- The existing uniform background transition supplies its own exact child
room and all-jet identity, with its original numerical estimate. On the owning
fringe obtain current/next band domains, extract actual child domains from
P.evaluation idx and apply exists_pointTaylorRoom. Use exists_band_room and,
for a raw parent, its actual local representative. Apply the matching room-jet
identity, then P.estimate. No new common-domain or requested-growth premise is
introduced and no supplied truncation is replaced.
Source: 04-calculus.tex:101–109,141–158,291–308,315–346. -/
theorem backgroundLabelTransition_exists_room_realization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (P : UniformBackgroundLabelTransition A E l sign j α M H K)
    (idx : ι) (hnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (A.test idx).admittedRegion H sign j .fringe) :
    ∃ (s : CurrentRoom C sign j)
      (r : ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).Representative)
      (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
        (atlasChildTerms l α P.truncation.terms)),
      s.lift = (E idx).lift sign j ∧
      ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).tag r = (E idx).lift sign j ∧
      S.room.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ ∧
      (A.test idx).input z ∈ s.domain ∧
      (A.test idx).input z ∈ ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r ∧
      (A.test idx).input z ∈ S.domain ∧
      (∀ word : List (ComplexDerivativeSlot (n + k)),
        (P.evaluation idx).jet word z = complexIndependentJet word
          (fun x => ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x -
            TaylorSeries.value (S.valuation x) (s.scaleValue j x)
              (atlasChildSeries l α P.truncation.terms)) ((A.test idx).input z)) ∧
      ∀ word : List (ComplexDerivativeSlot (n + k)), word ∈ Q.derivatives →
        ‖complexIndependentJet word
          (fun x => ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x -
            TaylorSeries.value (S.valuation x) (s.scaleValue j x)
              (atlasChildSeries l α P.truncation.terms)) ((A.test idx).input z)‖ ≤
          K * Real.exp (-M * (((A.test idx).geometry.determination sign j).scale j z).re) := by
  classical
  have hzj : z ∈ ((A.test idx).geometry.room sign j).domain := hz.1.1
  have hzn : z ∈ ((A.test idx).geometry.room sign ⟨j.val + 1, hnext⟩).domain :=
    (A.test idx).geometry.fringe_overlap sign j hnext hz.1
  obtain ⟨s, hxs, hsl, -, -⟩ := exists_band_room (E idx) sign j hzj
  obtain ⟨W, v, hW, hin, hatoms, -, hjet⟩ := (P.evaluation idx).local_formula z hz
  -- the parent atom and its actual representative
  have hparMem : (PacketAtom.backgroundRaw (C := C) l sign ⟨j.castSucc, α⟩) ∈
      (PacketFormula.backgroundLabelTransition l sign j α P.truncation.terms.toList).atoms :=
    mem_atoms_parent l sign j α P.truncation.terms.toList
  obtain ⟨r, hr0, hWr, hrEq⟩ := hatoms _ hparMem
  have hrtag : ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).tag r = (E idx).lift sign j :=
    hr0.trans ((E idx).backgroundRaw_lift l sign j α)
  have hxr : (A.test idx).input z ∈
      ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r := hWr hin
  -- the next-band child room, from the actual child atom domains
  have hfac : ∀ f ∈ termFactors (atlasChildTerms l α P.truncation.terms),
      z ∈ (E idx).backgroundRawDomain f.1 sign
        (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, f.2⟩ : PacketLabel m) := by
    intro f hf
    have hsplit : f.1 = l ∧ ∃ a ∈ P.truncation.terms, f.2 = Fin.snoc α a :=
      mem_termFactors_atlasChildTerms (d := j.val) (l := l) (α := α) hf
    obtain ⟨hf1, a, ha, hf2⟩ := hsplit
    have ha' : a ∈ P.truncation.terms.toList := by simpa using ha
    have hmem := (P.evaluation idx).atom_domains
      (PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a))
      (mem_atoms_child l sign j α P.truncation.terms.toList ha') hz
    rw [hf1, hf2]
    exact hmem
  obtain ⟨S, hxS, hSl⟩ := pointTaylorRoom (E idx) sign ⟨j.val + 1, hnext⟩
    (atlasChildTerms l α P.truncation.terms) hzn hfac
  -- the all-word jet identity
  have hjetid : ∀ word : List (ComplexDerivativeSlot (n + k)),
      (P.evaluation idx).jet word z = complexIndependentJet word
        (fun x => ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l α P.truncation.terms)) ((A.test idx).input z) := by
    have hpoint : (fun x =>
        (PacketFormula.backgroundLabelTransition l sign j α P.truncation.terms.toList).eval v x)
        =ᶠ[𝓝 ((A.test idx).input z)]
        (fun x => ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l α P.truncation.terms)) := by
      filter_upwards [hW.mem_nhds hin,
        (((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain_open r).mem_nhds hxr,
        S.domain_open.mem_nhds hxS, s.domain_open.mem_nhds hxs] with x hxW hxr' hxS' hxs'
      rw [backgroundLabelTransition_eval, series_value_atlasChildSeries (l := l)]
      have hpar : v (.backgroundRaw l sign ⟨j.castSucc, α⟩) x =
          ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x := hrEq hxW
      have hsum : (P.truncation.terms.toList.map fun (a : ℝ) =>
            Complex.exp ((-(a : ℂ)) * Complex.exp (v (.logarithm sign j j) x)) *
              v (.backgroundRaw l sign (PacketLabel.child j α a)) x).sum =
          (P.truncation.terms.toList.map fun (a : ℝ) =>
            Complex.exp ((-(a : ℂ)) * s.scaleValue j x) *
              (S.valuation x).factor (l, Fin.snoc α a)).sum := by
        by_cases hnil : P.truncation.terms.toList = []
        · rw [hnil]
          rfl
        · obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hnil
          have hlogMem : (PacketAtom.logarithm (C := C) sign j j) ∈
              (PacketFormula.backgroundLabelTransition l sign j α
                P.truncation.terms.toList).atoms :=
            mem_atoms_log l sign j α P.truncation.terms.toList (a := a0) ha0
          obtain ⟨rL, hrL0, hWrL, hrL⟩ := hatoms _ hlogMem
          have htagL : (C.logarithm sign j j).tag rL =
              (C.logarithm sign j j).tag (s.logarithm j) :=
            (hrL0.trans ((E idx).logarithm_lift sign j j)).trans
              (s.logarithm_lift j |>.trans hsl |>.symm)
          have hlogv : v (.logarithm sign j j) x =
              (C.logarithm sign j j).value (s.logarithm j) x :=
            (hrL hxW).trans ((C.logarithm sign j j).overlap rL (s.logarithm j) htagL
              ⟨hWrL hxW, ((s.mem_domain x).mp hxs').1 j⟩)
          have hlogexp : Complex.exp (v (.logarithm sign j j) x) = s.scaleValue j x := by
            rw [hlogv, CurrentRoom.scaleValue]
          refine congrArg List.sum (List.map_congr_left ?_)
          intro a ha
          have hmem : (l, Fin.snoc α a) ∈
              termFactors (atlasChildTerms l α P.truncation.terms) :=
            mem_termFactors (τ := TaylorTerm.factor l (Fin.snoc α a))
              (by
                rw [atlasChildTerms_eq_map]
                exact List.mem_map.mpr ⟨a, by simpa using ha, rfl⟩)
              (by simp [TaylorTerm.factor])
          obtain ⟨ra, hra0, hWra, hra⟩ := hatoms _
            (mem_atoms_child l sign j α P.truncation.terms.toList ha)
          have hfacx : (S.valuation x).factor (l, Fin.snoc α a) =
              ((C.backgroundAtlas l).raw sign
                ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, Fin.snoc α a⟩).value
                (S.factor ⟨(l, Fin.snoc α a), hmem⟩) x := by
            simp [TaylorRoom.valuation, TaylorRoom.factorValue, dite_eq_left hmem]
          have hchildv : v (.backgroundRaw l sign (PacketLabel.child j α a)) x =
              (S.valuation x).factor (l, Fin.snoc α a) := by
            rw [hfacx, hra hxW]
            exact (((C.backgroundAtlas l).raw sign
              ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, Fin.snoc α a⟩).overlap
                (S.factor ⟨(l, Fin.snoc α a), hmem⟩) ra
                (by
                  have h1 : ((C.backgroundAtlas l).raw sign
                      (PacketLabel.child j α a)).tag ra =
                      (E idx).lift sign ⟨j.val + 1, hnext⟩ :=
                    hra0.trans ((E idx).backgroundRaw_lift l sign ⟨j.val + 1, hnext⟩
                      (Fin.snoc α a))
                  have h2 : ((C.backgroundAtlas l).raw sign
                      ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, Fin.snoc α a⟩).tag
                      (S.factor ⟨(l, Fin.snoc α a), hmem⟩) =
                      (E idx).lift sign ⟨j.val + 1, hnext⟩ :=
                    (S.factor_lift ⟨(l, Fin.snoc α a), hmem⟩).trans hSl
                  exact h2.trans h1.symm)
                ⟨((S.mem_domain x).mp hxS').2 ⟨(l, Fin.snoc α a), hmem⟩, hWra hxW⟩).symm
          rw [hlogexp, hchildv]
      rw [hpar, hsum]
    intro word
    rw [hjet word]
    exact (complexIndependentJet_eventuallyEq hpoint word).self_of_nhds
  refine ⟨s, r, S, hsl, hrtag, hSl, hxs, hxr, hxS, hjetid, ?_⟩
  intro word hword
  rw [← hjetid word]
  exact P.estimate idx word hword z hz

end Hilbert16.ExponentialMonomial
