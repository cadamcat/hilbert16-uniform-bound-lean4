import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Germ identities of the current scales and the owning symbol

Source: 04-calculus.tex:315–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. All functions are `repValue`s on representatives at the lift `L` of the band containing the
point. (1) For a dependent node `l`, `flag_equations` on a current room containing `x` (from
`bandScale_local_coverage`; every representative of `bandScale` is a current room) gives
`log Z_l = ∑_q a_lq exp(log Z_q) + b_l` near `x`, so `Z_l = exp(∑_q a_lq Z_q + b_l)`; for a free
node `Z = exp(log Z) = x_{n+e}`. (2) `owningDerivativeValue room slot = -D(scaleValue i)`, and
`scaleSlotJet` differentiates `exp ∘ log` of the same lift. Germs at one lift agree by
`overlap`; `background` vs `backgroundAtlas` root by `background_raw_identity`.
Tools: `CurrentRoom.flag_equations` (PacketCalculus/CurrentMonomial.lean), `scaleValue`,
`scale_overlap` (PacketCalculus/OwningScaleFunctions.lean), `owningDerivativeValue`
(PacketCalculus/OwningDerivativeFunctions.lean), `C.background_raw_identity`,
`bandScale_local_coverage`, `LiftedFunction.overlap` (two representatives at one lift agree on
the intersection of their open domains, so `repValue` germs at a point do not depend on the
representative), `F.triangular`. -/

open Set Filter

/-- A finite family of germs holds simultaneously. -/
private theorem eventually_forall_fin {α : Type} {N : ℕ} {l : Filter α} {p : Fin N → α → Prop}
    (h : ∀ i, ∀ᶠ x in l, p i x) : ∀ᶠ x in l, ∀ i, p i x := by
  induction N with
  | zero =>
    filter_upwards with _x
    intro i
    exact Fin.elim0 i
  | succ N ih =>
    have hrest : ∀ᶠ x in l, ∀ i : Fin N, p i.succ x := ih fun i => h i.succ
    filter_upwards [h 0, hrest] with _x hx0 hxrest
    intro i
    cases i using Fin.cases with
    | zero => exact hx0
    | succ i => exact hxrest i

/-- The chosen representative agrees with any other representative at the same lift. -/
private theorem repValue_of_representative {d : ℕ} (f : LiftedFunction Tag d) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt f t x) :
    repValue f t x =ᶠ[nhds x] f.value r.representative := by
  classical
  have hne : Nonempty (RepresentativeAt f t x) := ⟨r⟩
  simp only [repValue, dif_pos hne]
  filter_upwards [(f.domain_open hne.some.representative).mem_nhds hne.some.contains,
    (f.domain_open r.representative).mem_nhds r.contains] with y hy₁ hy₂
  exact f.overlap _ _ (hne.some.same_lift.trans r.same_lift.symm) ⟨hy₁, hy₂⟩

/-- On a current room, a dependent scale is the exponential of its flag combination. -/
private theorem scale_flag_formula {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (R : CurrentRoom C sign j) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    {y : ComplexSpace (n + k)} (hy : y ∈ R.domain) :
    R.scaleValue l y =
      Complex.exp ((∑ q, (F.coefficient l q : ℂ) * R.scaleValue q y) +
        (C.background sign j l).value (R.background l) y) := by
  have hlog := (R.flag_equations y hy).2 l hl
  simp only [CurrentRoom.scaleValue]
  rw [hlog]

private theorem scale_flag_germ {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (R : CurrentRoom C sign j) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) :
    R.scaleValue l =ᶠ[nhds x] fun y =>
      Complex.exp ((∑ q, (F.coefficient l q : ℂ) * R.scaleValue q y) +
        (C.background sign j l).value (R.background l) y) := by
  filter_upwards [R.domain_open.mem_nhds hx] with y hy
  exact scale_flag_formula R l hl hy

/-- At a point of a band room of a test, read at the band lift: the scale of a dependent node
is the exponential of its flag combination of the scales and its background, the scale of a
free node is its coordinate, the scale `Z_{j,j}` has slot derivative `scaleSlotJet`, and the
owning symbol is minus that derivative. -/
theorem symbolScale_germs (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    (∀ l, l ∉ Set.range F.freeNode →
      repValue (bandScale C sign j l) (E.lift sign j) (T.input z) =ᶠ[nhds (T.input z)]
        fun y => Complex.exp ((∑ q, (F.coefficient l q : ℂ) *
          repValue (bandScale C sign j q) (E.lift sign j) (T.input z) y) +
          repValue ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) (E.lift sign j)
            (T.input z) y)) ∧
    (∀ e : Fin k, repValue (bandScale C sign j (F.freeNode e)) (E.lift sign j) (T.input z)
      =ᶠ[nhds (T.input z)] fun y => y (Fin.natAdd n e)) ∧
    (scaleSlotJet C sign j (E.lift sign j) (T.input z) slot =ᶠ[nhds (T.input z)]
      complexIndependentJet [slot] (repValue (bandScale C sign j j) (E.lift sign j) (T.input z))) ∧
    (repValue (owningDerivativeFunction C sign j slot) (E.lift sign j) (T.input z)
      =ᶠ[nhds (T.input z)] fun y => -complexIndependentJet [slot]
        (repValue (bandScale C sign j j) (E.lift sign j) (T.input z)) y) := by
  set x : ComplexSpace (n + k) := T.input z
  obtain ⟨_W, room, _hW, hWz, htag, hcov⟩ := bandScale_local_coverage E sign j j z hz
  have hx : x ∈ room.domain := hcov z ⟨hWz, hz⟩
  have hscale (i : Fin m) :
      repValue (bandScale C sign j i) (E.lift sign j) x =ᶠ[nhds x] room.scaleValue i :=
    repValue_of_representative (bandScale C sign j i) ⟨room, hx, htag⟩
  have hbg (l : Fin m) :
      repValue (C.background sign j l) (E.lift sign j) x =ᶠ[nhds x]
        (C.background sign j l).value (room.background l) :=
    repValue_of_representative (C.background sign j l)
      ⟨room.background l, ((room.mem_domain x).mp hx).2 l, (room.background_lift l).trans htag⟩
  have hlog :
      repValue (C.logarithm sign j j) (E.lift sign j) x =ᶠ[nhds x]
        (C.logarithm sign j j).value (room.logarithm j) :=
    repValue_of_representative (C.logarithm sign j j)
      ⟨room.logarithm j, ((room.mem_domain x).mp hx).1 j, (room.logarithm_lift j).trans htag⟩
  have hown :
      repValue (owningDerivativeFunction C sign j slot) (E.lift sign j) x =ᶠ[nhds x]
        owningDerivativeValue room slot :=
    repValue_of_representative (owningDerivativeFunction C sign j slot) ⟨room, hx, htag⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    refine (hscale l).trans ((scale_flag_germ room l hl hx).trans ?_)
    have hsum :
        (fun y => ∑ q, (F.coefficient l q : ℂ) * room.scaleValue q y) =ᶠ[nhds x]
          fun y => ∑ q, (F.coefficient l q : ℂ) *
            repValue (bandScale C sign j q) (E.lift sign j) x y := by
      filter_upwards [eventually_forall_fin fun q => (hscale q).symm] with y hy
      exact Finset.sum_congr rfl fun q _ => by rw [hy q]
    have hbackground :
        (fun y => (C.background sign j l).value (room.background l) y) =ᶠ[nhds x]
          repValue ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) (E.lift sign j) x := by
      rw [← C.background_raw_identity sign j l]
      exact (hbg l).symm
    filter_upwards [hsum, hbackground] with y hys hyb
    rw [hys, hyb]
  · intro e
    exact (hscale (F.freeNode e)).trans (room.free_scale_germ e x hx)
  · have hexp :
        (fun y => Complex.exp (repValue (C.logarithm sign j j) (E.lift sign j) x y)) =ᶠ[nhds x]
          room.scaleValue j := by
      filter_upwards [hlog] with y hy
      simp only [CurrentRoom.scaleValue, hy]
    exact complexIndependentJet_eventuallyEq (hexp.trans (hscale j).symm) [slot]
  · refine hown.trans ?_
    have hjet := complexIndependentJet_eventuallyEq (hscale j).symm [slot]
    filter_upwards [hjet] with y hy
    unfold owningDerivativeValue
    rw [hy]

end Hilbert16.OwningSymbols
