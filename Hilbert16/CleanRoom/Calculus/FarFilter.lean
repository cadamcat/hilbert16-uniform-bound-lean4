import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The far filter of a controlled family

The finitely many band logarithms and logarithm gaps of a flag at one level form one list of rate and gap expressions
(`farList`), a common far threshold of every controlled family (`commonFar_farList`). For a controlled family, a
threshold fixed before and a set of ordinary points, the points (member, time, ordinary point) strictly past the
prescribed backstep at which the fixed threshold and the list at a level hold form a decreasing family of sets as the
level grows; their filter (`farFilter`) has exactly the sets which contain one of them (`mem_farFilter`). So a property
which holds eventually along the far filter holds at every point where one common far threshold holds. Along the far
filter every band logarithm and every logarithm gap of the path of the member diverges, and so does the time, which the
logarithm of the smallest node of every path reads (`farFilter_log`, `farFilter_gap`, `farFilter_time`).
Source: `03-separation.tex:92–98`; `04-calculus.tex:46–55,59–72`; `07-regular.tex:598–603`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Set Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The gap of the logarithms of two bands. -/
def logGap (i j : Fin m) : RateExpression m := .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))

/-- All band logarithms and all logarithm gaps of a flag at one level. -/
def farList (m : ℕ) (T : ℝ) : RateThreshold m :=
  ⟨(Finset.univ : Finset (Fin m)).toList.map (fun j => (RateExpression.logarithm j, T)) ++
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).toList.map fun p => (logGap p.1 p.2, T)⟩

/-- The list at a level is a common far threshold of every controlled family. -/
theorem commonFar_farList {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (T : ℝ) :
    CommonFar A (farList m T) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨j, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hp' := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    exact Or.inr (Or.inr (Or.inl ⟨p.1, p.2, hp', rfl⟩))

theorem farList_log {T : ℝ} {P : FreePath F} {u : ℝ} (h : (farList m T).Ready P u) (j : Fin m) :
    T ≤ P.referenceLog j u :=
  h (RateExpression.logarithm j, T)
    (List.mem_append_left _ (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩))

theorem farList_gap {T : ℝ} {P : FreePath F} {u : ℝ} (h : (farList m T).Ready P u) {i j : Fin m} (ij : i < j) :
    T ≤ P.referenceLog i u - P.referenceLog j u := by
  have hmem : (logGap i j, T) ∈ (farList m T).comparisons :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij⟩), rfl⟩)
  have := h _ hmem
  simp only [logGap, RateExpression.eval] at this
  linarith

theorem farList_mono {T T' : ℝ} (le : T ≤ T') {P : FreePath F} {u : ℝ} (h : (farList m T').Ready P u) :
    (farList m T).Ready P u := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact le.trans (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact le.trans (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))

variable {R : PacketRequest m n k b} {ι : Type}

/-- The points of a family past the backstep, in a set of ordinary points, at which a fixed list and the list at a
level hold. -/
def farSets (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n)) (T : ℝ) :
    Set (ι × ℝ × Space n) :=
  {x | x.2.2 ∈ O ∧ (A.test x.1).workingAnchor - R.backstep < x.2.1 ∧ far₀.Ready (A.test x.1).path x.2.1 ∧
    (farList m T).Ready (A.test x.1).path x.2.1}

theorem farSets_anti (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    {T T' : ℝ} (le : T ≤ T') : farSets A far₀ O T' ⊆ farSets A far₀ O T :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, farList_mono le hx.2.2.2⟩

/-- The far filter of a family: the sets which eventually contain the far-ready points at every level. -/
def farFilter (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n)) :
    Filter (ι × ℝ × Space n) :=
  ⨅ T : ℝ, 𝓟 (farSets A far₀ O T)

/-- A set is eventual along the far filter exactly when it contains the far-ready points at one level. -/
theorem mem_farFilter (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    {s : Set (ι × ℝ × Space n)} : s ∈ farFilter A far₀ O ↔ ∃ T : ℝ, farSets A far₀ O T ⊆ s := by
  have directed : Directed (· ≥ ·) fun T : ℝ => 𝓟 (farSets A far₀ O T) := by
    intro T T'
    exact ⟨max T T', principal_mono.mpr (farSets_anti A far₀ O (le_max_left T T')),
      principal_mono.mpr (farSets_anti A far₀ O (le_max_right T T'))⟩
  rw [farFilter, mem_iInf_of_directed directed]
  simp only [mem_principal]

/-- A property eventual along the far filter holds at every far-ready point of one level. -/
theorem eventually_farFilter (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    {p : ι × ℝ × Space n → Prop} (h : ∀ᶠ x in farFilter A far₀ O, p x) :
    ∃ T : ℝ, ∀ x ∈ farSets A far₀ O T, p x :=
  (mem_farFilter A far₀ O).mp h

theorem farFilter_mem_sets (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    (T : ℝ) : ∀ᶠ x in farFilter A far₀ O, x ∈ farSets A far₀ O T :=
  (mem_farFilter A far₀ O).mpr ⟨T, Subset.rfl⟩

/-- Along the far filter the logarithm of every band of the path of the member diverges. -/
theorem farFilter_log (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    (j : Fin m) : Tendsto (fun x : ι × ℝ × Space n => (A.test x.1).path.referenceLog j x.2.1)
      (farFilter A far₀ O) atTop :=
  tendsto_atTop.mpr fun M => (farFilter_mem_sets A far₀ O M).mono fun _ hx => farList_log hx.2.2.2 j

/-- Along the far filter the gap of the logarithms of every two bands of the path of the member diverges. -/
theorem farFilter_gap (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))
    {i j : Fin m} (ij : i < j) : Tendsto (fun x : ι × ℝ × Space n =>
      (A.test x.1).path.referenceLog i x.2.1 - (A.test x.1).path.referenceLog j x.2.1) (farFilter A far₀ O) atTop :=
  tendsto_atTop.mpr fun M => (farFilter_mem_sets A far₀ O M).mono fun _ hx => farList_gap hx.2.2.2 ij

/-- Along the far filter the time diverges: the logarithm of the smallest node of every path is the exponential of the
time past its start, which lies before the backstep. -/
theorem farFilter_time (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n)) :
    Tendsto (fun x : ι × ℝ × Space n => x.2.1) (farFilter A far₀ O) atTop := by
  refine tendsto_atTop.mpr fun M => (farFilter_mem_sets A far₀ O (Real.exp M)).mono fun x hx => ?_
  have start : (A.test x.1).path.start < x.2.1 := (A.test x.1).path_backstep.trans_lt hx.2.1
  have h := farList_log hx.2.2.2 (A.test x.1).path.smallestNode
  rw [(A.test x.1).path.smallest_log x.2.1 start] at h
  exact Real.exp_le_exp.mp h

/-- Along the far filter the point is past the start of the path of its member. -/
theorem farFilter_start (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n)) :
    ∀ᶠ x in farFilter A far₀ O, (A.test x.1).path.start < x.2.1 :=
  (farFilter_mem_sets A far₀ O 0).mono fun x hx => (A.test x.1).path_backstep.trans_lt hx.2.1

#print axioms commonFar_farList
#print axioms farList_log
#print axioms farList_gap
#print axioms farList_mono
#print axioms mem_farFilter
#print axioms eventually_farFilter
#print axioms farFilter_log
#print axioms farFilter_gap
#print axioms farFilter_time
#print axioms farFilter_start

end Hilbert16.CleanRoom
