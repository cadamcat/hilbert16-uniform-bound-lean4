import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.Retest.PrefixSupport
/-! # One radius for the old coefficient rooms

Finitely many atlases have one ball about the germ inside their coefficient rooms at the leaves of finitely many exponents and at
the children below the budgets of finitely many transitions at the last band: each coefficient room is an open neighbourhood of the
germ, and below a bound a node has finitely many children. Adding the radius of that ball to the item sets of the symbols of each
part keeps their items and supplies a ball inside the coefficient rooms of all the old atlases
which the old items of the part read.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open Hilbert16.ExponentialMonomial (castLeaf)
open scoped Topology

section Ball

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {c : Space N}

/-- Finitely many atlases have one ball about the germ inside their coefficient rooms at the leaves of finitely many exponents and at
the children below the budgets of finitely many transitions at the last band. -/
theorem exists_ball_subset_coefficientRooms {ι : Type} [Finite ι] (A : ι → PacketAtlas Tag F N c)
    (Lv : Finset (FlagExponent m)) (Lt : List (TransitionRequest m)) :
    ∃ ρ > 0, ∀ x sign,
      (∀ ν ∈ Lv, Metric.ball (fun l => (c l : ℂ)) ρ ⊆ coefficientRoom (A x) sign (prefixOf (Fin.last m) ν)) ∧
      ∀ τ ∈ Lt, τ.sign = sign → ∀ a' ∈ (A x).tree.children sign τ.band τ.prefixValues, a' < max 0 τ.budget + 1 →
        ∀ h : (PacketLabel.child τ.band τ.prefixValues a').1.val = m,
          Metric.ball (fun l => (c l : ℂ)) ρ ⊆ coefficientRoom (A x) sign (castLeaf _ h) := by
  classical
  have room (x : ι) (sign : Bool) (ν : Space m) : ∀ᶠ y in 𝓝 (fun l => (c l : ℂ)), y ∈ coefficientRoom (A x) sign ν :=
    (coefficientRoom_open (A x) sign ν).mem_nhds (coefficientRoom_contains (A x) sign ν)
  have ev : ∀ᶠ y in 𝓝 (fun l => (c l : ℂ)), ∀ x sign,
      (∀ ν ∈ Lv, y ∈ coefficientRoom (A x) sign (prefixOf (Fin.last m) ν)) ∧
      ∀ τ ∈ Lt.toFinset, τ.sign = sign →
        ∀ a' ∈ (A x).tree.children sign τ.band τ.prefixValues ∩ Iio (max 0 τ.budget + 1),
          ∀ h : (PacketLabel.child τ.band τ.prefixValues a').1.val = m, y ∈ coefficientRoom (A x) sign (castLeaf _ h) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun sign => ?_
    refine ((eventually_all_finset Lv).mpr fun ν _ => room x sign _).and ?_
    refine (eventually_all_finset Lt.toFinset).mpr fun τ _ => ?_
    by_cases hs : τ.sign = sign
    · have fin : ((A x).tree.children sign τ.band τ.prefixValues ∩ Iio (max 0 τ.budget + 1)).Finite :=
        ((A x).tree.children_left_finite sign τ.band τ.prefixValues (max 0 τ.budget + 1)).subset
          (inter_subset_inter_right _ Iio_subset_Iic_self)
      refine ((fin.eventually_all).mpr fun a' _ => ?_).mono fun y hy _ => hy
      by_cases h : (PacketLabel.child τ.band τ.prefixValues a').1.val = m
      · exact (room x sign (castLeaf _ h)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => (h h').elim
    · exact Eventually.of_forall fun y h => (hs h).elim
  obtain ⟨ρ, ρ0, ball⟩ := Metric.eventually_nhds_iff_ball.mp ev
  exact ⟨ρ, ρ0, fun x sign => ⟨fun ν hν y hy => (ball y hy x sign).1 ν hν,
    fun τ hτ hs a' ha' lt h y hy => (ball y hy x sign).2 τ (List.mem_toFinset.mpr hτ) hs a' ⟨ha', lt⟩ h⟩⟩

end Ball

section Symbols

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)

/-- The exponents of finitely many old items. -/
def itemExponents (T : Finset (OldItem m q)) : Finset (FlagExponent m) :=
  T.image fun o => match o with
    | .raw _ ν => ν
    | .transition _ ν _ => ν

theorem raw_mem_itemExponents {T : Finset (OldItem m q)} {s : Source m q} {ν : FlagExponent m} (h : OldItem.raw s ν ∈ T) :
    ν ∈ itemExponents T :=
  Finset.mem_image.mpr ⟨_, h, rfl⟩

/-- The transitions which the symbol items of one part ask, for all symbols. -/
def symbolPartTransitions (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) : List (TransitionRequest m) :=
  (Finset.univ : Finset (Fin m × Fin q × Bool)).toList.flatMap fun y => symbolTransitions β T y.1 y.2.1 y.2.2 bands

/-- The radius of one ball about the germ inside the coefficient rooms of all the source atlases at the exponents of the old items of a
part and at the children of its asked symbol transitions at the last band. -/
def symbolRadius (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) : ℝ :=
  Classical.choose (exists_ball_subset_coefficientRooms (c := Fin.append b u)
    (fun y : Option (Fin m) × Source m q =>
      packetAtlas symbols (SheetService.memberAtlas C y.1) y.2)
    (itemExponents T) (symbolPartTransitions β T bands))

theorem symbolRadius_spec (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :
    0 < symbolRadius symbols C β T bands ∧ ∀ (x : Option (Fin m) × Source m q) sign,
      (∀ ν ∈ itemExponents T, Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) (symbolRadius symbols C β T bands) ⊆
        coefficientRoom (packetAtlas symbols (SheetService.memberAtlas C x.1) x.2) sign
          (prefixOf (Fin.last m) ν)) ∧
      ∀ τ ∈ symbolPartTransitions β T bands, τ.sign = sign →
        ∀ a' ∈ (packetAtlas symbols (SheetService.memberAtlas C x.1) x.2).tree.children sign
          τ.band τ.prefixValues, a' < max 0 τ.budget + 1 →
        ∀ h : (PacketLabel.child τ.band τ.prefixValues a').1.val = m,
          Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) (symbolRadius symbols C β T bands) ⊆
            coefficientRoom (packetAtlas symbols (SheetService.memberAtlas C x.1) x.2) sign
              (castLeaf _ h) :=
  Classical.choose_spec (exists_ball_subset_coefficientRooms (c := Fin.append b u)
    (fun y : Option (Fin m) × Source m q =>
      packetAtlas symbols (SheetService.memberAtlas C y.1) y.2)
    (itemExponents T) (symbolPartTransitions β T bands))

/-- The item sets of the symbols with the radius of the symbol rooms of each part added. -/
def withSymbolRadius (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) :
    Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m :=
  fun T bands =>
    { labels := (symbolSet T bands).labels
      uses := (symbolSet T bands).uses
      transitions := (symbolSet T bands).transitions
      radii := symbolRadius symbols C β T bands :: (symbolSet T bands).radii
      radii_pos := fun ρ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact (symbolRadius_spec symbols C β T bands).1
        · exact (symbolSet T bands).radii_pos ρ h }

variable (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m)

theorem withSymbolRadius_transitions (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :
    (withSymbolRadius symbols C β symbolSet T bands).transitions = (symbolSet T bands).transitions := rfl

/-- A demand kept by an item set of the symbols is kept by it with the radius added. -/
theorem DemandKept.withSymbolRadius {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {N : ℕ} {c : Space N}
    {D : PacketRequest m N k c} (h : DemandKept (symbolSet T bands) D) :
    DemandKept (Series.withSymbolRadius symbols C β symbolSet T bands) D :=
  ⟨h.labels, h.uses, h.transitions, h.normalizations, h.requirements,
    let ⟨ρ, hρ, ball⟩ := h.room; ⟨ρ, List.mem_cons_of_mem _ hρ, ball⟩⟩

/-- The selected radius serves all raw coefficient domains, including
the equations and the main source in every background. -/
theorem rawRooms_withSymbolRadius (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :
    ∃ ρs ∈ (withSymbolRadius symbols C β symbolSet T bands).radii,
      ∀ (s : Option (Fin m)) (src : Source m q) (sign : Bool) (ν : FlagExponent m), OldItem.raw src ν ∈ T →
        Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
          coefficientRoom (packetAtlas symbols (SheetService.memberAtlas C s) src) sign (prefixOf (Fin.last m) ν) :=
  ⟨symbolRadius symbols C β T bands, List.mem_cons_self .., fun s src sign ν raw =>
    ((symbolRadius_spec symbols C β T bands).2 (s, src) sign).1 ν (raw_mem_itemExponents raw)⟩

/-- With the radius added, each part has a radius of its symbols whose ball lies in the coefficient rooms of the symbol atlases at the
leaves of the raw symbol items of the part and at the children below the budgets of its asked symbol transitions at the last band. -/
theorem symbolRooms_withSymbolRadius (clean : Bool) (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :
    ∃ ρs ∈ (withSymbolRadius symbols C β symbolSet T bands).radii,
      ∀ (s : Option (Fin m)) (j : Fin m) (i : Fin q) (im : Bool) (sign : Bool),
        (∀ ν : FlagExponent m, OldItem.raw (.symbol j i im) ν ∈ T →
          ν ∈ readLabels symbols (SheetService.memberAtlas C s) (SheetService.memberClean clean s) sign (.symbol j i im) m →
          Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
            coefficientRoom (packetAtlas symbols (SheetService.memberAtlas C s) (.symbol j i im)) sign
              (prefixOf (Fin.last m) ν)) ∧
        ∀ (j₀ : Fin m) (ν : FlagExponent m) (β' : ℝ),
          (⟨sign, j₀, prefixOf j₀.castSucc ν, β'⟩ : TransitionRequest m) ∈ symbolTransitions β T j i im bands → j₀.val + 1 = m →
          ∀ a' ∈ (packetAtlas symbols (SheetService.memberAtlas C s) (.symbol j i im)).tree.children sign j₀
            (prefixOf j₀.castSucc ν),
          a' < max 0 β' + 1 → ∀ h : (PacketLabel.child j₀ (prefixOf j₀.castSucc ν) a').1.val = m,
            Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
              coefficientRoom (packetAtlas symbols (SheetService.memberAtlas C s) (.symbol j i im)) sign (castLeaf _ h) := by
  obtain ⟨-, spec⟩ := symbolRadius_spec symbols C β T bands
  refine ⟨symbolRadius symbols C β T bands, List.mem_cons_self .., fun s j i im sign => ⟨fun ν raw _ =>
    (spec (s, .symbol j i im) sign).1 ν (raw_mem_itemExponents raw), fun j₀ ν β' hτ _ a' ha' lt h =>
    (spec (s, .symbol j i im) sign).2 ⟨sign, j₀, prefixOf j₀.castSucc ν, β'⟩ ?_ rfl a' ha' lt h⟩⟩
  exact List.mem_flatMap.mpr ⟨(j, i, im), Finset.mem_toList.mpr (Finset.mem_univ _), hτ⟩

end Symbols

#print axioms exists_ball_subset_coefficientRooms
#print axioms rawRooms_withSymbolRadius
#print axioms symbolRooms_withSymbolRadius
#print axioms DemandKept.withSymbolRadius

end Hilbert16.CleanRoom.Series
