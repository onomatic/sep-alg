import SepAlg.PartialMonoid

def resource (α : Type) := { S : ((α → α) × Set (α → α)) // S.1 ∈ S.2 ∧ id ∈ S.2 }


def basis {α : Type} (S : resource α) : Set (α → α) := (S).val.2

def point {α : Type} (S : resource α) : (α → α) := (S).val.1

theorem point_in_basis {α} {S : resource α} : point S ∈ basis S := by
  rw [point, basis]
  obtain ⟨h, h'⟩ := S.property
  exact h

theorem id_in_basis {α} {S : resource α} : id ∈ basis S := by
  rw [basis]
  obtain ⟨h, h'⟩ := S.property
  exact h'


def merge {α : Type} (S : resource α) (S' : resource α) : resource α :=
  let prf := by
    apply (And.intro)
    · simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
      use (point S)
      apply (And.intro)
      · exact point_in_basis
      use (point S')
      refine ⟨point_in_basis (S := S'), ?_⟩
      simp only [point]
      rfl
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
    use id
    simp only [Function.id_comp]
    simp only [id_in_basis, true_and]
    use id
    simp only [id_in_basis, true_and]
    rfl
  ⟨(S.val.1 ∘ S'.val.1, (⨆f∈(basis S),⨆g∈(basis S'), {f ∘ g})  ), prf ⟩

def empty {α : Type} : resource α :=
  let prf := by
    apply (And.intro) <;> simp <;> rfl
  ⟨(id, {id}), prf⟩

theorem empty_basis {α : Type} {x : α → α}: x ∈ basis empty ↔ x = id := by
 simp [basis, empty]
 apply (Iff.intro)
 intro h
 aesop
 aesop

theorem in_merge {α} {f : α → α} {S S' : resource α} : f ∈ basis S → f ∈ basis (merge S S') := by
  intro h
  rw [basis, merge]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  use f
  refine ⟨h, ?_⟩
  use id
  simp [id_in_basis]
  rfl

theorem in_merge' {α} {f : α → α} {S S' : resource α} : f ∈ basis S' → f ∈ basis (merge S S') := by
  intro h
  rw [basis, merge]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  use id
  refine ⟨id_in_basis, ?_⟩
  use f
  simp [h]
  rfl

theorem in_merge_both {α} {f g : α → α} {S S' : resource α} :
        f ∈ basis S → g ∈ basis S' →  (f ∘ g) ∈ basis (merge S S') := by
  intro h h'
  rw [basis, merge]
  simp_all [basis]
  use f
  refine ⟨h, ?_⟩
  use g
  refine ⟨h', ?_⟩
  rfl


theorem in_merge_iff {α} {f : α → α} {S S' : resource α} :
     f ∈ basis (merge S S') ↔ (f ∈ basis S) ∨
                              (f ∈ basis S') ∨
                              (∃g ∈ (basis S), ∃h ∈ (basis S'), f = g ∘ h) := by
  apply (Iff.intro)
  · intro h
    rw [merge] at h
    simp only [Set.iSup_eq_iUnion] at h
    simp only [basis, Set.mem_iUnion, exists_prop] at h
    obtain ⟨i, ih, i', ih', i_in⟩ := h
    obtain ⟨i_eq⟩ := i_in
    apply Or.intro_right
    apply Or.intro_right
    use i
    apply And.intro
    · rwa [basis]
    use i'
    apply And.intro
    · rwa [basis]
    rfl
  · intro h
    obtain f_in_S | f_in_S' | f_comp := h
    · exact (in_merge f_in_S)
    · exact (in_merge' f_in_S')
    · obtain ⟨g, g_in, h, h_in, fgh⟩ := f_comp
      simp only [basis, merge, Set.iSup_eq_iUnion,
                 Set.mem_iUnion, exists_prop]
      use g
      apply And.intro
      · exact Set.mem_of_subset_of_mem (fun ⦃a⦄ a_1 ↦ a_1) g_in
      use h
      apply And.intro
      · exact Set.mem_of_subset_of_mem (fun ⦃a⦄ a_1 ↦ a_1) h_in
      subst fgh
      rfl

theorem mem_basis_merge {α} {f : α → α} {S S' : resource α} :
    f ∈ basis (merge S S') ↔ ∃ g ∈ basis S, ∃ h ∈ basis S', f = g ∘ h := by
  simp only [basis, merge, Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  rfl

@[ext]
lemma resource_eqI {x y : resource α} (h: point x = point y) (h': basis x = basis y) : x = y := by
  obtain ⟨xv, xp⟩ := x
  obtain ⟨yv, yp⟩ := y
  simp_all [point, basis]
  grind

lemma point_merge : point (merge x y) = point x ∘ point y := by
 simp [merge, point]


instance {α : Type} : pam (resource α) where
  D := fun S S' => ∀f∈(basis S), ∀g∈(basis S'), f ∘ g = g ∘ f
  mul := merge
  d_assoc := by
    intro x y z
    apply Iff.intro
    intro h
    obtain ⟨h, h'⟩ := h
    constructor
    case mp.left =>
      intro f f_in g g_in
      have c := h' f f_in g (in_merge g_in)
      assumption
    case mp.right =>
      intro f f_in g g_in
      rw [in_merge_iff] at f_in
      obtain f_in_basis_x | f_in_basis_y | f_in_basis_comp := f_in
      · exact h' f f_in_basis_x g (in_merge' g_in)
      · exact h f f_in_basis_y g g_in
      · obtain ⟨g', g'_in, h'', h_in', fgh⟩ := f_in_basis_comp
        subst fgh
        rw [Function.comp_assoc]
        have c := h' g' g'_in (h'' ∘ g) (in_merge_both h_in' g_in)
        rw [c]
        have c' := h h'' h_in' g g_in
        have c'' := h' g' g'_in h'' (in_merge h_in')
        aesop
    case mpr =>
      intro h
      obtain ⟨h_left, h_right⟩ := h
      apply (And.intro)
      · intro f f_in_y g g_in_z
        exact h_right f (in_merge' f_in_y) g g_in_z
      · intro f f_in_x g g_in_yz
        obtain g_in_basis_y | g_in_basis_z | g_in_basis_comp := in_merge_iff.1 (g_in_yz)
        · exact (h_left f f_in_x g g_in_basis_y)
        · exact (h_right f (in_merge f_in_x) g g_in_basis_z )
        · obtain ⟨g', g'_in_y, h, h_in_z, fgh⟩ := g_in_basis_comp
          subst fgh
          rw [<- Function.comp_assoc]
          have c := h_left f f_in_x g' g'_in_y
          have c' := h_right f (in_merge f_in_x) h h_in_z
          have c'' := h_right g' (in_merge' g'_in_y) h h_in_z
          have c''' := h_right (f ∘ g') (in_merge_both f_in_x g'_in_y) h h_in_z
          aesop
  mul_assoc := by
    intro x y z _ _
    apply resource_eqI
    · rfl
    · ext f
      simp only [mem_basis_merge]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
        exact ⟨a ∘ b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
        exact ⟨a, ha, b ∘ c, ⟨b, hb, c, hc, rfl⟩, rfl⟩
  D_commutative := by
   intro x y
   apply (Iff.intro) <;> grind
  mul_commutative := by
   intro x y h
   ext a
   simp [point_merge]
   have h := h (point x) (point_in_basis) (point y) (point_in_basis)
   exact (imp_iff_right (congrFun h a)).mp fun a ↦ a
   simp [mem_basis_merge]
   grind
  E := {empty}
  unit_existL := by
   intro a
   use empty
   refine ⟨rfl, ?_⟩
   simp [empty_basis]
  unit_existR := by
   intro a
   use empty
   refine ⟨rfl, ?_⟩
   simp [empty_basis]
  unit_addL := by
   intro x e h h'
   obtain ⟨h⟩ := h
   ext
   simp [point_merge]
   simp [empty, point]
   simp [mem_basis_merge, empty_basis]
  unit_addR := by
   intro x e h h'
   obtain ⟨h⟩ := h
   ext
   simp [point_merge]
   simp [empty, point]
   simp [mem_basis_merge, empty_basis]
  units_eq := by
   intro x y h h' hyp
   obtain ⟨x⟩ := h
   obtain ⟨y⟩ := h'
   rfl
