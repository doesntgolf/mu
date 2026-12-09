(
	ordering.min nat 3 5, ordering.max nat 3 5,
	ordering.clamp nat 2 4 9, ordering.clamp nat 2 4 0,
	ordering.flip #less, ordering.compare #equal #greater,
	; ordering has a compare of its own, for orderings
	ordering.min ordering #greater #less
)
