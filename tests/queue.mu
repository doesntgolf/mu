let q = queue.push #c (queue.push #b (queue.push #a queue.empty)) in
(
	queue.elements q, queue.size q,
	queue.pop q [#ok (x, rest) -> (x, queue.elements (queue.push #d rest)), #none -> (#none, &#nil)],
	queue.pop queue.empty
)
