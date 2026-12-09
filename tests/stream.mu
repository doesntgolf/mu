let n = stream.from 0 in
(
	stream.take 5 n, stream.get 10 n,
	stream.take 3 (stream.map (fun x -> nat.mul x x) (stream.drop 2 n)),
	stream.take 3 (stream.zip n (stream.repeat #x)),
	stream.take 6 (stream.interleave n (stream.repeat 0)),
	stream.take 8 (stream.unfold (fun (a, b) -> (a, (b, nat.add a b))) (0, 1)),
	stream.take 4 (stream.iterate (fun x -> nat.mul x 2) 1)
)
